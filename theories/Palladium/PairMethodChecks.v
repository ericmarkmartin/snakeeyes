From Stdlib Require Import String ZArith.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Objects CheckGraph Indexed SequenceStorage.
From SnakeEyes.Palladium Require Import Language Safety Sequences Examples Named Analysis
  MethodEffect DynamicMethods Identity PairAnalysis PairBootstrap PairExamples PairMethods
  PairMethodSound.

Local Open Scope string_scope.
Local Notation base := (paired_model 100%Z 5 receivers).
Local Notation profile shared := (profile_of (pair_headers shared) pair_kinds).
Local Notation start shared head :=
  (pair_start (two_lists shared head) receivers (pair_headers shared) pair_kinds (pair_rows head)).
Local Notation machine table :=
  (named_machine (Name := string) (effectful_methods base 5 (lift_methods (table_lookup table)))).

Definition check_pair_methods shared head table :=
  inspect_pair_table TrackUpdates 100%Z (profile shared) table "a" "b" (starting_pair (pair_rows head)).

Definition pair_methods_safe shared head table body φ :=
  adequate (Λ := machine table) NotStuck
    (NamedFrame [("a",3);("b",7)] [] body) (start shared head,None)
    (λ out σ, φ out ∧ exit_valid objects out σ).

Lemma from_pair_methods shared head table body r (φ : outcome nat -> Prop) :
  head = 3 ∨ head = 4 ∨ head = 7 ->
  check_pair_methods shared head table body = Some r ->
  (∀ out, admits 5 r out -> φ out) ->
  pair_methods_safe shared head table body φ.
Proof.
  intros Hhead. refine (pair_table_sound TrackUpdates 100%Z 5 (two_lists shared head)
    receivers (pair_headers shared) pair_kinds (pair_rows head) "a" "b" _ _ _ _ _ table body r φ).
  - done.
  - apply check_closed_exact. destruct Hhead as [-> | [-> | ->]]; destruct shared; done.
  - done.
  - done.
  - apply check_live_exact. by destruct shared.
Qed.

Lemma from_exact_methods shared head table body z :
  head = 3 ∨ head = 4 ∨ head = 7 ->
  check_pair_methods shared head table body = Some (single_value z) ->
  pair_methods_safe shared head table body (λ out, out = Returned z).
Proof.
  intros Hhead Hcheck. eapply from_pair_methods; [done|exact Hcheck|].
  intros out Hout. eapply proves_value_sound; last exact Hout.
  rewrite /proves_value /=. by rewrite Z.eqb_refl.
Qed.

Definition replace_seven : method_table := [(Override 7, (Install (Override 9),7%Z))].
Definition read_neighbor name : named string paired_call :=
  NCall (ApplyHook (Install (Override 7))) "a"
    (NBindLength "saved" "a" (NBindLength "fresh" "b" (NReturnScalar name))).

(* The first method returns 7 and rewrites its own class. A distinct
   receiver follows the new method only if it shares that class. *)
Example neighbor_dispatch :
  pair_methods_safe true 7 replace_seven (read_neighbor "saved") (λ out, out = Returned 7%Z) ∧
  pair_methods_safe true 7 replace_seven (read_neighbor "fresh") (λ out, out = Returned 9%Z) ∧
  pair_methods_safe false 7 replace_seven (read_neighbor "fresh") (λ out, out = Returned 1%Z).
Proof.
  split; last split. all: apply from_exact_methods; [by right; right|done].
Qed.

Definition append_seven : method_table := [(Override 7, (AppendSelf,7%Z))].
Definition guarded_length_item : named string paired_call :=
  NBindItem "candidate" "a" 0 (NCopy "alias" "candidate"
    (NTryCall (RequireIdentity Second) "candidate"
      (NCall (ApplyHook (Install (Override 7))) "a"
        (NBindLength "ignored" "alias" (NCall (ApplyHook (Install StoredLength)) "b"
          (NBindItem "self" "b" 1 (NReturnLength "self")))))
      "mismatch" (NReturnLength "a"))).

(* A successful guard refines the copied alias. The method writes
   the second receiver to its own index 1. Reloading that cell
   recovers its identity and the post-call count. *)
Example through_guard_and_cell head :
  head = 3 ∨ head = 4 ∨ head = 7 ->
  pair_methods_safe true head append_seven guarded_length_item (λ out, out = Returned 2%Z).
Proof. intros Hhead. by apply from_exact_methods. Qed.

Example separate_class_may_miss :
  pair_methods_safe false 7 append_seven guarded_length_item
    (λ out, out = Returned 2%Z ∨ out = Raised 5).
Proof.
  eapply from_pair_methods with (r := Report (Some (singleton_range 2%Z)) true);
    [by right; right|done|].
  intros [z|e] Hout.
  - left. destruct Hout as [Hlo Hhi]. by rewrite (Z.le_antisymm _ _ Hhi Hlo).
  - right. by destruct Hout as [_ ->].
Qed.

(* Any chosen method can change the first receiver. Its neighbor's
   single item survives even if the two share their class. *)
Definition dynamic_neighbor : named string paired_call :=
  NCall (ApplyHook Reconfigure) "a" (NBindLength "ignored" "a"
    (NCall (ApplyHook (Install StoredLength)) "b" (NReturnLength "b"))).

Example dynamic_neighbor_preserved :
  pair_methods_safe true 7
    [(Override 7,(TryAppendSelf,7%Z)); (Override 8,(ClearList,0%Z))] dynamic_neighbor
    (λ out, out = Returned 1%Z ∨ out = Raised 5).
Proof.
  eapply from_pair_methods with (r := Report (Some (singleton_range 1%Z)) true);
    [by right; right|done|].
  intros [z|e] Hout.
  - left. destruct Hout as [Hlo Hhi]. by rewrite (Z.le_antisymm _ _ Hhi Hlo).
  - right. by destruct Hout as [_ ->].
Qed.

Definition unclassified_length : named string paired_call :=
  NBindItem "candidate" "a" 0 (NReturnLength "candidate").

Example unknown_receiver_requires_contract :
  check_pair_methods true 7 append_seven unclassified_length = None ∧
  check_pair_methods true 7 [] unclassified_length =
    Some (Report (Some (Interval 0 100)) true).
Proof. done. Qed.
