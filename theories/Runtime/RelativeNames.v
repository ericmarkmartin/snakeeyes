From Stdlib Require Import List ZArith ssreflect.
From SnakeEyes.Runtime Require Import Result Effects OnError Text Codecs Dictionary Mutation
  Lookup Names Modules ImportCache.
Import ListNotations.
Local Open Scope Z_scope.

(* Split at the first dot. A leading dot and the absence of any dot are
   different, even for malformed import names. *)
Fixpoint first_part (name : text) : option text :=
  match name with
  | [] => None
  | c :: rest =>
      if c =? 46 then Some [] else option_map (cons c) (first_part rest)
  end.

Fixpoint parent (name : text) : option text :=
  match name with
  | [] => None
  | c :: rest =>
      match parent rest with
      | Some p => Some (c :: p)
      | None => if c =? 46 then Some [] else None
      end
  end.

Fixpoint ascend (extra : nat) (pkg : text) : option text :=
  match extra with
  | O => Some pkg
  | S n => match parent pkg with None => None | Some p => ascend n p end
  end.

Definition qualify (base name : text) :=
  match name with [] => base | _ => base ++ 46 :: name end.

Lemma first_prefix name prefix :
  first_part name = Some prefix -> first_part prefix = None /\
  exists rest, name = prefix ++ 46 :: rest.
Proof.
  revert prefix. induction name as [|c name IH]; first discriminate.
  intros prefix. simpl. destruct (c =? 46) eqn:Hdot.
  - intros H. injection H as <-. apply Z.eqb_eq in Hdot. subst c. by split; [|exists name].
  - destruct (first_part name) as [p|]; last discriminate.
    specialize (IH p eq_refl). destruct IH as [Hx [r Hr]].
    intros H. injection H as <-. split; [simpl; by rewrite Hdot Hx|by exists r; rewrite {1}Hr].
Qed.

Lemma parent_prefix name base :
  parent name = Some base -> exists tail, name = base ++ 46 :: tail /\ ~ In 46 tail.
Proof.
  revert base. induction name as [|c name IH]; first discriminate.
  simpl. destruct (parent name) as [p|] eqn:Hp.
  - intros base H. injection H as <-. destruct (IH p eq_refl) as (tail & Heq & H).
    exists tail. rewrite {1}Heq. done.
  - destruct (c =? 46) eqn:Hdot; last discriminate.
    intros base H. injection H as <-. apply Z.eqb_eq in Hdot. subst c. exists name.
    split; first done. clear IH. induction name as [|c rest IH]; first done.
    simpl in Hp. destruct (parent rest) eqn:Hr; first discriminate.
    destruct (c =? 46) eqn:Hc; first discriminate.
    apply Z.eqb_neq in Hc. simpl. intros [Heq|Hrest]; [congruence|by apply IH].
Qed.

Example sibling : option_map (fun base => qualify base [99]) (ascend 1 [97;46;98]) =
  Some [97;46;99].
Proof. reflexivity. Qed.
Example too_high : ascend 2 [97;46;98] = None.
Proof. reflexivity. Qed.

Inductive issue :=
  | MissingName | BadName | EmptyName | NegativeLevel | BadGlobals | MissingGlobalName
  | BadPackage | BadSpecParent | BadGlobalName | NoParent | TooHigh | MissingPrefix.
Inductive warning := PackageDiffers | Fallback.

Record resolver (W O P E : Type) := {
  registry : cache W O P E;
  tables : table_model W O E;
  parent_key : O;
  path_key : O;
  equal : O -> O -> effect W bool E;
  warn : warning -> effect W unit E;
  failure : issue -> W -> E -> W -> Prop
}.
Arguments registry {W O P E} _.
Arguments tables {W O P E} _.
Arguments parent_key {W O P E} _.
Arguments path_key {W O P E} _.
Arguments equal {W O P E} _.
Arguments warn {W O P E} _.
Arguments failure {W O P E} _.

Definition retained {O} (value : option O) :=
  match value with None => [] | Some x => [x] end.

Section Resolve.
  Context {W O P E : Type}.
  Variable m : resolver W O P E.
  Let reg := registry m.
  Let ops := module_ops reg.
  Let dicts := dictionaries (names ops).
  Let strings := Codecs.strings (codec_ops ops).
  Local Notation drop := (release_value ops).
  Local Notation drops := (release_all drop).

  Definition present (obj : option O) :=
    match obj with
    | None => None
    | Some x =>
        match same reg x (none_value ops) with left _ => None | right _ => Some x end
    end.

  Definition checked_text why x : effect W text E := fun w =>
    match payload strings w x with
    | Some s => succeed s w
    | None => reject (failure m why) w
    end.

  Definition prefix obj source part : effect W O E :=
    substring strings obj source 0 (character_count part).

  Definition ancestor extra (package : text) : effect W text E :=
    match package with
    | [] => reject (failure m NoParent)
    | _ => match ascend extra package with
           | None => reject (failure m TooHigh)
           | Some base => succeed base
           end
    end.

  (* On success release spec before taking a substring, then release
     package before constructing the final qualified string. *)
  Definition finish spec pkg package name extra : effect W O E :=
    chain (on_error drops (retained spec ++ [pkg]) (ancestor extra package)) (fun base =>
        chain (cleanup drop pkg (chain (cleanup drops (retained spec) (succeed tt))
          (fun _ => prefix pkg package base))) (fun obj =>
          match name with
          | [] => succeed obj
          | _ => cleanup drop obj (build strings (qualify base name))
          end)).

  Definition get_parent spec :=
    get (lookups (names ops)) Attribute spec (parent_key m).

  Definition check_spec pkg spec :=
    match present spec with
    | None => succeed tt
    | Some s => chain (get_parent s) (fun p =>
      chain (cleanup drop p (equal m pkg p)) (fun ok =>
        if ok then succeed tt else warn m PackageDiffers))
    end.

  Definition from_package spec pkg name extra :=
    chain (on_error drops (retained spec ++ [pkg])
      (chain (checked_text BadPackage pkg) (fun package =>
       chain (check_spec pkg spec) (fun _ => succeed package))))
      (fun package => finish spec pkg package name extra).

  Definition from_spec s name extra :=
    chain (on_error drop s (get_parent s)) (fun pkg =>
      chain (on_error drops [s; pkg] (checked_text BadSpecParent pkg))
        (fun package => finish (Some s) pkg package name extra)).

  (* __path__ is tested for membership. Its value need not be truthy.
     When absent, truncate __name__ at the last dot before ascending. *)
  Definition fallback_name globals spec pkg name extra :=
    let temps := retained spec ++ [pkg] in
    chain (on_error drops temps
      (chain (checked_text BadGlobalName pkg) (fun package =>
       chain (key_call (tables m) (ContainsKey Dictionary) globals (path_key m))
         (fun has_path => succeed (package,has_path)))))
      (fun found =>
        let '(package,has_path) := found in
        if has_path then finish spec pkg package name extra else
        match parent package with
        | None => cleanup drops temps (reject (failure m NoParent))
        | Some part =>
            chain (on_error drops temps (prefix pkg package part)) (fun shortened =>
              chain (discard reg pkg) (fun _ => finish spec shortened part name extra))
        end).

  Definition lookup globals field := lookup_value dicts globals (key_for ops field).

  Definition fallback globals spec name extra :=
    chain (on_error drops (retained spec)
      (chain (warn m Fallback) (fun _ => chain (lookup globals ModuleName)
        (fun found => match found with
         | None => reject (failure m MissingGlobalName)
         | Some pkg => succeed pkg
         end)))) (fun pkg => fallback_name globals spec pkg name extra).

  Definition choose globals pkg spec name extra :=
    match pkg, present spec with
    | Some p, _ => from_package spec p name extra
    | None, Some s => from_spec s name extra
    | None, None => fallback globals spec name extra
    end.

  Definition package globals :=
    chain (lookup globals ModulePackage) (fun found =>
      match found, present found with
      | Some p, None => cleanup drop p (succeed None)
      | _, _ => succeed found
      end).

  Definition resolve_dict globals name extra :=
    chain (package globals) (fun pkg =>
      chain (on_error drops (retained pkg) (lookup globals ModuleSpec))
        (fun spec => choose globals pkg spec name extra)).

  Inductive resolve (globals : option O) (name : text) (extra : nat) (w : W) :
      api_result O E -> W -> Prop :=
  | NoGlobals e after : globals = None -> failure m MissingGlobalName w e after ->
      resolve globals name extra w (Raised e) after
  | WrongGlobals g e after : globals = Some g -> ~ dictionary dicts w g ->
      failure m BadGlobals w e after -> resolve globals name extra w (Raised e) after
  | WithGlobals g out after : globals = Some g -> dictionary dicts w g ->
      resolve_dict g name extra w out after -> resolve globals name extra w out after.
End Resolve.
