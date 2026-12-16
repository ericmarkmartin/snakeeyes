From Stdlib Require Import Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Methods CodeNames.
From SnakeEyes.Iris Require Import Allocation.
From SnakeEyes.Palladium Require Import SavedGlobalModel SavedGlobalGraph.

(* Class 1 supplies target and trigger. The module binding has already
   changed to 8. In particular it cannot keep original method 5 alive.
   Two code objects are permanent roots of this registry. A wrapper
   records the function that was installed when the getter ran. *)
Definition method_codes := [17;18].
Definition method_base :=
  <[17 := Some (global_plain [])]> (<[18 := Some (global_plain [])]>
    (binding_heap EchoInstalled)).
Definition method_class phase := put_attribute global_class target_key (selected_target phase).
Definition method_start phase := <[1 := Some (method_class phase)]> method_base.
Definition method_history := list binding_state.
Definition method_world := (binding_state * method_history)%type.
Definition fresh_wrapper (history : method_history) := 20 + length history.

Fixpoint method_rows (phase : binding_state) (history : method_history) : object_heap nat :=
  match history with
  | [] => method_start phase
  | old :: earlier =>
      <[fresh_wrapper earlier := Some (method_record 0 (selected_target old) 2)]>
        (method_rows phase earlier)
  end.
Definition method_heap (w : method_world) := method_rows w.1 w.2.
Definition allocate_wrapper (w : method_world) := (w.1,w.1::w.2).
Definition change_method (w : method_world) := (EchoInstalled,w.2).

Lemma initial_methods phase : heap_closed (method_start phase).
Proof.
  have Hbase : heap_closed method_base.
  { apply heap_allocate; [|done|by apply initial_record_valid; [exists global_meta, []|]].
    apply heap_allocate; [apply binding_closed|done|].
    by apply initial_record_valid; [exists global_meta, []|]. }
  apply heap_put_attribute; [done|done|].
  destruct phase; [by exists (global_plain [6])|by exists (global_plain [6])|
    by exists (global_plain [])].
Qed.

Lemma prior_entries w i :
  i < 20 -> method_heap w !! i = method_start w.1 !! i.
Proof.
  destruct w as [phase history]. unfold method_heap. cbn [fst snd].
  intros Hi. induction history as [|old history IH]; first done.
  cbn [method_rows]. by rewrite lookup_insert_ne; [|unfold fresh_wrapper; lia].
Qed.

Lemma unallocated_method w i :
  fresh_wrapper w.2 ≤ i -> method_heap w !! i = None.
Proof.
  destruct w as [phase history]. unfold method_heap, fresh_wrapper. cbn [fst snd].
  induction history as [|old history IH]; cbn [method_rows length]; intros Hi.
  - unfold method_start, method_base, binding_heap, binding_base.
    repeat (rewrite lookup_insert_ne; last lia).
    apply lookup_gset_to_gmap_None. set_solver by lia.
  - rewrite lookup_insert_ne; [apply IH|unfold fresh_wrapper]; lia.
Qed.

Local Ltac prior_method := rewrite /object_at prior_entries; [done|cbn [selected_target]; lia].

Lemma method_code_live w :
  Forall (live (method_heap w)) method_codes.
Proof.
  constructor; first (exists (global_plain []); prior_method).
  constructor; [exists (global_plain []); prior_method|done].
Qed.

Lemma method_closed w : heap_closed (method_heap w).
Proof.
  destruct w as [phase history]. induction history as [|old history IH]; first apply initial_methods.
  apply heap_allocate; [exact IH|exact (unallocated_method (phase,history) _ (Nat.le_refl _))|].
  apply method_record_valid.
  - exists global_meta, []. split; last done.
    change (method_heap (phase,old::history) !! 0 = Some (Some global_meta)).
    rewrite prior_entries; [done|lia].
  - change (live (method_heap (phase,old::history)) (selected_target old)).
    destruct old; [exists (global_plain [6])|exists (global_plain [6])|exists (global_plain [])];
      prior_method.
  - exists global_receiver. change (method_heap (phase,old::history) !! 2 = Some (Some global_receiver)).
    rewrite prior_entries; [done|lia].
Qed.

Lemma method_tables w :
  code_table (method_heap w) 9 0 16 (name_ids target_names) ∧
  code_table (method_heap w) 4 0 15 (name_ids trigger_names).
Proof.
  split; [exists (global_plain [16]), (global_names [12])|
    exists (global_plain [15]), (global_names [13])];
    unfold object_at; rewrite !prior_entries; try lia; done.
Qed.

Local Lemma replace_existing (d : object_record nat) key a b :
  put_attribute (put_attribute d key a) key b = put_attribute d key b.
Proof.
  unfold put_attribute. cbn [class_id kind attributes extra_edges]. by rewrite insert_insert_eq.
Qed.

Lemma method_change w :
  <[1 := Some (put_attribute (method_class w.1) target_key 8)]> (method_heap w) =
    method_heap (change_method w).
Proof.
  destruct w as [phase history]. unfold method_heap, change_method. cbn [fst snd].
  induction history as [|old history IH].
  - cbn [method_rows]. by rewrite /method_start insert_insert_eq /method_class replace_existing.
  - cbn [method_rows]. rewrite (insert_insert_ne _ 1 (fresh_wrapper history));
      [by rewrite IH|unfold fresh_wrapper; lia].
Qed.

(* Allocation records are immutable in this profile. The newest
   method keeps its captured target even if the class now differs. *)
Lemma latest_wrapper phase old history :
  represents_target (method_heap (phase,old::history)) 0 (fresh_wrapper history)
    (Target (selected_target old) (Some 2)).
Proof.
  change (method_heap (phase,old::history) !! fresh_wrapper history =
    Some (Some (method_record 0 (selected_target old) 2))).
  unfold method_heap. cbn [fst snd method_rows]. by rewrite lookup_insert_eq.
Qed.
