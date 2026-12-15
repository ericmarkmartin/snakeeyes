From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Search IterSearch.
From SnakeEyes.CAPI Require Import Binary Search.
From SnakeEyes.CPython Require Import Probe SearchCode SearchFrame SearchDispatch.

Section Search.
  Context `{!refinedcG Σ} {W O C E : Type}.
  Variable model : search_model W O C E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Local Notation limit := (max_int ssize_t).

  Definition search_action_post it (action : effect W Z E) p q seq key w v : iProp Σ :=
    (receiver p seq ∗ receiver q key ∗ ∃ out after, ⌜action w out after⌝ ∗
      ⌜val_to_Z v it = Some (encode_result id (-1) out).1⌝ ∗
      runtime after (encode_result id (-1) out).2)%I.

  (* An internal search always returns Py_ssize_t and always iterates.
     In particular it cannot recursively select sq_contains. *)
  Definition iter_search_spec op iter : iProp Σ :=
    (□ ∀ p q seq key w, receiver p seq -∗ receiver q key -∗ runtime w None -∗
      WP call_iter_search iter p q op
      {{ search_action_post ssize_t (iter_search limit model op seq key) p q seq key w }})%I.

  Lemma wp_linear_search_api get iter op api :
    op <> Contains ->
    fntbl_entry api (search_body get iter op) -∗ iter_search_spec op iter -∗
    search_spec model runtime receiver op api.
  Proof.
    iIntros (Hop) "#Hfn #Hiter !>". iIntros (p q seq key w) "Hp Hq Hw".
    iApply (wp_linear_search _ _ _ _ _ _ _ Hop with "Hfn").
    iApply (wp_wand with "(Hiter Hp Hq Hw)"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (out after Hrun) "Hresult".
    iExists out, after. iSplit.
    - iPureIntro. rewrite dispatch_search. by destruct op.
    - by destruct op, out.
  Qed.

  Theorem wp_PySequence_Count iter api :
    fntbl_entry api (impl_PySequence_Count iter) -∗ iter_search_spec Count iter -∗
    search_spec model runtime receiver Count api.
  Proof. exact (wp_linear_search_api iter iter Count api ltac:(done)). Qed.

  Theorem wp_PySequence_Index iter api :
    fntbl_entry api (impl_PySequence_Index iter) -∗ iter_search_spec FirstIndex iter -∗
    search_spec model runtime receiver FirstIndex api.
  Proof. exact (wp_linear_search_api iter iter FirstIndex api ltac:(done)). Qed.

  Theorem wp_PySequence_In contains api :
    fntbl_entry api (impl_PySequence_In contains) -∗ search_spec model runtime receiver Contains contains -∗
    search_spec model runtime receiver Contains api.
  Proof.
    iIntros "#Hfn #Hcontains !>" (p q seq key w) "Hp Hq Hw".
    by iApply (wp_sequence_in_forward with "Hfn (Hcontains Hp Hq Hw)").
  Qed.

  Lemma contains_answer it (action : effect W Z E) p q seq key w v :
    (forall out after, action w out after -> search_call limit model Contains seq key w out after) ->
    search_action_post it action p q seq key w v -∗
    contains_result it (search_post model runtime receiver Contains p q seq key w) v.
  Proof.
    iIntros (Hlift) "(Hp & Hq & H)". iDestruct "H" as (out after Hstep Hv) "Hw".
    have Hcall := Hlift out after Hstep.
    have Hrange := search_result (m:=limit) ltac:(done) Hcall.
    iExists (encode_result id (-1) out).1. iSplit.
    - iPureIntro. split; first done. destruct out as [n|]; last done.
      change (n = 0 \/ n = 1) in Hrange. by destruct Hrange as [->| ->].
    - iIntros (u Hu). iFrame "Hp Hq". iExists out, after. iSplit; first done.
      destruct out; by iFrame.
  Qed.

  Variable targets : W -> O -> option addr.

  Definition contains_access : iProp Σ :=
    (□ ∀ p seq w, receiver p seq -∗ runtime w None -∗
      ⌜present (targets w seq) = contains_slot model w seq⌝ ∗
      ∃ t m, contains_fields p t m (targets w seq) ∗
        (contains_fields p t m (targets w seq) -∗ receiver p seq ∗ runtime w None))%I.

  Definition contains_slot_spec : iProp Σ :=
    (□ ∀ p q seq key w slot, ⌜targets w seq = Some slot⌝ -∗
      receiver p seq -∗ receiver q key -∗ runtime w None -∗
      WP call_pair (fn_loc slot) p q
      {{ search_action_post i32 (member_call model seq key) p q seq key w }})%I.

  Theorem wp_PySequence_Contains get iter api :
    fntbl_entry api (impl_PySequence_Contains get iter) -∗ fntbl_entry get impl_Py_TYPE -∗
    contains_access -∗ contains_slot_spec -∗ iter_search_spec Contains iter -∗
    search_spec model runtime receiver Contains api.
  Proof.
    iIntros "#Hfn #Hget #Haccess #Hslot #Hiter !>" (p q seq key w) "Hp Hq Hw".
    iDestruct ("Haccess" with "Hp Hw") as "[%Hpresent H]".
    iDestruct "H" as (t m) "[Hfields Hclose]".
    iApply (wp_contains_dispatch with "Hfn Hget Hfields"). iIntros "Hfields".
    iDestruct ("Hclose" with "Hfields") as "[Hp Hw]".
    destruct (targets w seq) as [slot|] eqn:Hlookup.
    - iApply (wp_wand with "(Hslot [] Hp Hq Hw)"); first done.
      iIntros (v) "H". iApply (contains_answer with "H").
      intros out after Hstep. by rewrite dispatch_search /use_contains -Hpresent.
    - iApply (wp_wand with "(Hiter Hp Hq Hw)"). iIntros (v) "H".
      iApply (contains_answer with "H").
      intros out after Hstep. by rewrite dispatch_search /use_contains -Hpresent.
  Qed.
End Search.
