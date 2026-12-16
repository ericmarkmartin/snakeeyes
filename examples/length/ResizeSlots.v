From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Result Effects EffectTrace Length Truth Indexed
  SequenceStorage GraphCollection GraphList SignedScript AppendLength FallibleAppend.
From SnakeEyes.Iris Require Import Contract Effects Ownership AppendLength FallibleAppend.
From SnakeEyes.CAPI Require Import Binary Binding Size Truth Status.
From SnakeEyes.CPython Require Import NoMemoryGuard GCTrackFrame ReserveState ReservePool
  ListRuntime ListAppendApi ListAliasAppend.
From SnakeEyes.Examples.Length Require Import Code Proof AppendLength.
Local Open Scope Z_scope.

Section Slots.
  Context `{Countable Id, !refinedcG Σ}.
  Local Notation state := (queue_state Id).
  Variable runtime : state -> option Id -> iProp Σ.
  Variable receiver : loc -> Id -> iProp Σ.
  Variable failure : state -> Id -> Prop.
  Local Notation pair append := (int_binding (E:=Id) status_code (λ p, call_pair append p p)).
  Local Notation call := (list_call runtime receiver).

  Definition self append := call (FallibleAppend.append failure) (pair append).

  Lemma length_slot slot append :
    fntbl_entry slot (impl_client_append_box_length append) -∗ self append -∗
    call (FallibleAppend.respond failure report_seven) (size_binding slot).
  Proof.
    iIntros "#Hslot #Hself !>" (p x w Hyes) "Hp Hw".
    iApply (AppendLength.body slot append with "Hslot").
    iPoseProof (FallibleAppend.answer runtime receiver failure (pair append) report_seven
      with "Hself") as "#H".
    by iApply ("H" with "[//] Hp Hw").
  Qed.

  Lemma truth_slot slot append :
    fntbl_entry slot (impl_client_append_box_truth append) -∗ self append -∗
    call (FallibleAppend.respond failure false) (truth_binding IsTrue slot).
  Proof.
    iIntros "#Hslot #Hself !>" (p x w Hyes) "Hp Hw".
    iApply (wp_client_append_box_truth with "Hslot").
    iPoseProof (FallibleAppend.answer runtime receiver failure (pair append) false
      with "Hself") as "#H".
    iPoseProof ("H" $! p x w with "[//] Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "Hrun".
    iDestruct "Hrun" as ([[]|e] Hv) "Hrun".
    - iExists (Returned false). by iFrame.
    - iExists (Raised e). by iFrame.
  Qed.
End Slots.

Section Physical.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable o : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.
  Variable thread interp cls mt : loc.
  Variable rw : reserve_world.
  Local Notation state := (queue_state Id).
  Variable identify : state -> loc -> Id.
  Local Notation pool := (at_pool token γ η ptr outside resident o c d thread interp cls mt).
  Local Notation selected := (selected_error interp rw).
  Variable loan : loc -> Id -> iProp Σ.
  Hypothesis address : forall p x, loan p x -∗ ⌜p = ptr x⌝.

  (* The model can choose any representation for physical exceptions.
     The active resource preserves the precise CPython address even if
     several addresses map to the same logical exception identifier. *)
  Definition failure (w : state) e := e = identify w selected.
  Definition active w (err : option Id) : iProp Σ :=
    match err with
    | None => pool rw (graph w) None
    | Some e => (⌜failure w e⌝ ∗ pool (consume_reserve rw) (graph w) (Some selected))%I
    end.

  Variable effects : sequence_effects Id loc.

  Theorem append_contract appenv resize append :
    list_append_code token o c d appenv resize append -∗ self active loan failure append.
  Proof.
    iIntros "#Hcode !>" (p x w Hyes) "Hp Hw".
    iDestruct (address with "Hp") as %->.
    rewrite /SignedScript.available in Hyes.
    destruct (target w x) as [[h xs]|] eqn:Ht; last discriminate.
    have Hrow := proj1 (target_exact _ _ _ _) Ht.
    iPoseProof (wp_alias_append token γ η ptr outside resident o c d thread interp cls mt effects
      appenv resize append x (graph w) h xs rw Hrow with "Hcode Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[[%Hv Hw]|[%Hv Hw]]".
    - iExists (Returned tt). iSplit; first done. iExists (edit w x h (xs ++ [x])).
      iFrame "Hp". iSplit; last done.
      iPureIntro. apply (append_exact failure _ _ _ _ _ _ Hrow). by left.
    - iExists (Raised (identify w selected)). iSplit; first done. iExists w.
      iFrame "Hp". iSplit; last by iSplit.
      iPureIntro. apply (append_exact failure _ _ _ _ _ _ Hrow).
      right. by exists (identify w selected).
  Qed.
End Physical.
