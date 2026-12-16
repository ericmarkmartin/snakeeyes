From Stdlib Require Import ZArith Lia List.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace CheckGraph Indexed
  SequenceStorage GraphTuple GraphCollection GraphCollectionAPI GraphIndex GraphList
  GraphListEdit GraphSlot GraphSigned SignedScript GraphCollectionExample.
From SnakeEyes.Iris Require Import Contract Effects Ownership Methods OperatorPhase ItemCalls
  GraphList GraphListRelease SequenceBootstrap GraphSigned SignedScript SignedExecution GraphListExample.

Local Notation state := (queue_state nat).
Local Notation base m := (SignedScript.callbacks config bounds m).
Local Notation seq m := (SignedScript.model config bounds m).
Local Notation owned := (({[+ 8 +]} ⊎ {[+ 4 +]}) : gmultiset nat).

(* Class eleven directly inherits from the built-in list class one.
   The sequence payload and class edges are part of a checked heap. *)
Definition derived := SequenceHeader 11 ∅ [].
Definition classes := <[11 := Some (ObjectRecord 0 (ClassBases [1]) ∅ [])]> initial.
Definition before := QueueState
  (put_payload (SequenceWorld classes ∅) 8 derived (Published ListPayload sample)) [] [] [9].
Definition flipped := edit before 8 derived [4;5;5].
Definition replaced := edit (edit flipped 8 derived sample) 8 derived [5;4;4].
Definition shortened := edit (edit replaced 8 derived [4;4;5]) 8 derived [4;5].
Definition rejected := edit shortened 8 derived [5;4].

Lemma valid : safe config before.
Proof.
  constructor.
  - apply check_live_exact. reflexivity.
  - reflexivity.
  - intros []. all: apply check_class_exact; reflexivity.
  - apply check_live_exact. reflexivity.
  - intros e. apply check_live_exact. reflexivity.
  - repeat constructor. set_solver.
  - intros x Hx. have -> : x = 9 by set_solver. reflexivity.
Qed.

Lemma closed : heap_closed (heap before).
Proof. apply check_closed_exact. vm_compute. reflexivity. Qed.

Lemma direct w x after : release_item (storage config) x w after <-> after = w.
Proof.
  destruct w as [g xs saved later], after as [g' xs' saved' later'].
  rewrite /storage /= /same_queue /=. split.
  - by intros [[-> [-> ->]] ->].
  - intros Heq. by injection Heq as -> -> -> ->.
Qed.

Lemma before_row : subclass config before 8 derived sample.
Proof. split; [done|discriminate]. Qed.

Section Cases.
  Variable m : Z.
  Hypothesis fits : (3 <= m)%Z.

  Lemma flipped_read :
    effect_at (λ w, sequence_read (seq m) 8 w (-1)) before (Returned 5) flipped.
  Proof.
    exact (negative_read config bounds m before 8 derived sample (-1) before_row
      ltac:(lia) fits).
  Qed.

  Lemma signed_set :
    effect_at (λ w, sequence_write (seq m) (Some 4) 8 w (-2)) flipped (Returned tt) replaced.
  Proof.
    have Hrow : subclass config flipped 8 derived [4;5;5] by split; [done|discriminate].
    intros out after. rewrite (negative_write config bounds m flipped 8 derived
      [4;5;5] (-2) (Some 4) _ _ Hrow ltac:(lia) fits).
    change (out = Returned tt /\ release_item (storage config) 5 replaced after <->
      out = Returned tt /\ after = replaced).
    by rewrite direct.
  Qed.

  Lemma signed_delete :
    effect_at (λ w, sequence_write (seq m) None 8 w (-3)) replaced (Returned tt) shortened.
  Proof.
    have Hrow : subclass config replaced 8 derived [5;4;4] by split; [done|discriminate].
    intros out after. rewrite (negative_write config bounds m replaced 8 derived
      [5;4;4] (-3) None _ _ Hrow ltac:(lia) fits).
    change (out = Returned tt /\ release_item (storage config) 4 shortened after <->
      out = Returned tt /\ after = shortened).
    by rewrite direct.
  Qed.

  Lemma rejected_set :
    effect_at (λ w, sequence_write (seq m) (Some 4) 8 w (-3)) shortened (Raised 6) rejected.
  Proof.
    have Hrow : subclass config shortened 8 derived [4;5] by split; [done|discriminate].
    have Hfits : (2 <= m)%Z by lia.
    intros out after. by rewrite (negative_write config bounds m shortened 8 derived
      [4;5] (-3) (Some 4) _ _ Hrow ltac:(lia) Hfits).
  Qed.
End Cases.

Lemma failed_measure :
  effect_at (λ w, sequence_write (seq 2) None 8 w (-1)) before (Raised 6) flipped.
Proof.
  exact (SignedScript.negative_overflow config bounds 2 (write_item (seq 2) None) Delete
    before 8 derived sample (-1) before_row ltac:(lia) ltac:(done)).
Qed.

Section Resources.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat),
            !ghost_varG Σ (option nat), !ghost_varG Σ state}.
  Local Notation active := (GraphList.runtime config).
  Local Notation profile_at γ η δ ζ m :=
    (services config bounds m γ η δ ζ (postpone γ)).
  Local Notation stayed :=
    (λ (_ : gmultiset nat) (_ : nat) (w after : state), after = w).

  Lemma setup :
    ⊢ |==> ∃ γ η δ ζ, active γ η δ ζ before None ∗ root γ 8 ∗ root γ 4.
  Proof.
    iMod (SequenceBootstrap.start config before owned valid) as (γ η δ ζ) "(Hw & _ & _ & Hr)".
    - apply put_consistent. intros x h phase. by rewrite lookup_empty.
    - apply public_put. by apply public_empty.
    - exact closed.
    - intros x Hx. have [->|->] : x = 8 \/ x = 4 by multiset_solver.
      all: apply check_live_exact; reflexivity.
    - intros x Hx. inversion Hx.
    - intros x Hx. inversion Hx.
    - iEval (rewrite big_sepMS_disj_union !big_sepMS_singleton) in "Hr".
      iModIntro. iExists γ,η,δ,ζ. iFrame "Hr". by iExists owned.
  Qed.

  Lemma get γ η δ ζ :
    root γ 8 -∗ active γ η δ ζ before None ==∗
    root γ 8 ∗ root γ 5 ∗ active γ η δ ζ flipped None.
  Proof.
    iIntros "Hx Hw".
    iApply (SignedExecution.get config bounds 3 (base 3) γ η δ ζ
      (profile_at γ η δ ζ 3) before 8 (-1) (Returned 5) flipped
      (reads_terminate config bounds 3 γ η δ ζ (postpone γ))
      (flipped_read 3 ltac:(lia)) with "[] Hx Hw").
    iApply (SignedScript.reads config bounds 3 γ η δ ζ (postpone γ)).
  Qed.

  Lemma change γ η δ ζ m w i v answer next :
    effect_at (λ current, sequence_write (seq m) v 8 current i) w answer next ->
    root γ 8 -∗ accepted_ref (root γ) v -∗ active γ η δ ζ w None ==∗
    root γ 8 ∗ accepted_ref (root γ) v ∗ active γ η δ ζ next (pending answer).
  Proof.
    iIntros (Hstep) "Hx Hv Hw".
    iPoseProof (postponed config γ η δ ζ profile) as "#Hdrop".
    iApply (SignedExecution.change config bounds m (base m) γ η δ ζ
      (profile_at γ η δ ζ m) (postpone γ) stayed w 8 i v answer next
      (writes_terminate config bounds m γ η δ ζ (postpone γ) (realize_postpone γ))
      (realize_postpone γ) Hstep with "[] Hdrop Hx Hv Hw").
    by iApply (SignedScript.writes config bounds m γ η δ ζ (postpone γ) stayed with "Hdrop").
  Qed.

  (* Keep the acquired copy of five while changing two slots, and
     retain the original assignment value after a rejected write. *)
  Lemma combined :
    ⊢ |==> ∃ γ η δ ζ, active γ η δ ζ rejected (Some 6) ∗
      root γ 8 ∗ root γ 4 ∗ root γ 5.
  Proof.
    iMod setup as (γ η δ ζ) "(Hw & Hx & Hy)".
    iMod (get γ η δ ζ with "Hx Hw") as "(Hx & Hkeep & Hw)".
    iMod (change γ η δ ζ 3 flipped (-2) (Some 4) (Returned tt) replaced
      (signed_set 3 ltac:(lia)) with "Hx Hy Hw") as "(Hx & Hy & Hw)".
    iMod (change γ η δ ζ 3 replaced (-3) None (Returned tt) shortened
      (signed_delete 3 ltac:(lia)) with "Hx [] Hw") as "(Hx & _ & Hw)"; first done.
    iMod (change γ η δ ζ 3 shortened (-3) (Some 4) (Raised 6) rejected
      (rejected_set 3 ltac:(lia)) with "Hx Hy Hw") as "(Hx & Hy & Hw)".
    iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.

  Lemma overflow :
    ⊢ |==> ∃ γ η δ ζ, active γ η δ ζ flipped (Some 6) ∗ root γ 8 ∗ root γ 4.
  Proof.
    iMod setup as (γ η δ ζ) "(Hw & Hx & Hy)".
    iMod (change γ η δ ζ 2 before (-1) None (Raised 6) flipped
      failed_measure with "Hx [] Hw") as "(Hx & _ & Hw)"; first done.
    iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.
End Resources.
