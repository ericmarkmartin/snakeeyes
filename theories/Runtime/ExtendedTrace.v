From Stdlib Require Import List ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects Evaluation VectorArguments
  CacheProgram EvalScene ExtendedStages ExtendedProgram ExtendedScene.
Import ListNotations.

Definition result k :=
  match k with
  | DefaultsError | NamesError => Raised memory_error
  | LookupError => Raised EvalScene.lookup_error
  | NoStorage => Returned None
  | FunctionError => Raised build_error
  | Duplicate => Raised arity_error
  | BodyError => Raised body_error
  | ReturnDefaults => Returned (Some defaults_tuple)
  | _ => Returned (Some value)
  end.
Definition error k := pending (result k).

(* The configured function has three positional slots and one free
   variable. Its two keyword-only slots can be supplied by defaults. *)
Definition fields :=
  Constructor code_id global_id ambient (Some defaults_tuple) (Some kw_defaults) (Some cells).
Definition activation k keys := Prepare (function_id,global_id,args k,keys).

Definition called k :=
  match k with
  | Positional => [Construct fields;activation k None;Dispatch;Release function_id None None]
  | FunctionError => [Construct fields]
  | _ =>
      [Construct fields;activation k (Some names_tuple)] ++
      (match k with Duplicate => [] | _ => [Dispatch] end) ++
      [Release function_id (error k) (Some 3)]
  end.

Definition prepared k :=
  match k with
  | LookupError => []
  | Positional => called k
  | NamesError => [Names 2]
  | NoStorage => [Names 2;Reserve 3;Release names_tuple None None]
  | _ =>
      [Names 2;Reserve 3;Install names_tuple
        [left_key;match k with Duplicate => left_key | _ => right_key end]
        [value;value;value]] ++ called k ++
      [Release names_tuple (error k) (Some 3);Free 3]
  end.

Definition trace k :=
  [Defaults [value;value]] ++
    match k with
    | DefaultsError => []
    | _ => [Lookup global_id] ++ prepared k ++ [Release defaults_tuple (error k) None]
    end.
Definition final k := Scene k None (trace k).

Theorem schedule k :
  ExtendedProgram.run services (input k) (initial k) = (result k,final k).
Proof. destruct k; by vm_compute. Qed.

Definition final_roots k rs := register rs (issued id (result k)).
Theorem exact k rs out t :
  evaluate (ExtendedProgram.counted services) (input k) (initial k,rs) out t ↔
  out = result k ∧ t = (final k,final_roots k rs).
Proof. exact (exact_counted services (input k) _ rs _ _ (schedule k) out t). Qed.

Lemma failures_preserve k rs :
  result k = Returned None ∨ (∃ e,result k = Raised e) -> final_roots k rs = rs.
Proof. intros [Hnull|[e He]]; rewrite /final_roots; [by rewrite Hnull|by rewrite He]. Qed.

Lemma successful_alias rs :
  final_roots Aliases rs = rs ⊎ {[+ value +]} ∧
  final_roots ReturnDefaults rs = rs ⊎ {[+ defaults_tuple +]}.
Proof. done. Qed.

Lemma duplicate_skips_dispatch :
  trace Duplicate =
    [Defaults [value;value];Lookup global_id;Names 2;Reserve 3;
     Install names_tuple [left_key;left_key] [value;value;value];Construct fields;
     activation Duplicate (Some names_tuple);
     Release function_id (Some arity_error) (Some 3);
     Release names_tuple (Some arity_error) (Some 3);Free 3;
     Release defaults_tuple (Some arity_error) None].
Proof. done. Qed.
