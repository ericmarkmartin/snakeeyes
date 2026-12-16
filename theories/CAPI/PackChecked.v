From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Indexed Construction SequenceStorage
  BuilderProfile TuplePack Packing.
From SnakeEyes.Iris Require Import Contract ArgumentList Ownership Methods TuplePack PackState Packing.
From SnakeEyes.CAPI Require Import Ssize Reference Binding TuplePack HandleTable HandleDrop
  CheckedHandle RootPointer PackLink.

Section Checked.
  Context `{Countable Id, !Infinite Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_mapG Σ Id (sequence_entry Id), !ghost_varG Σ (option Id)}.
  Variable policy : builder_profile Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Variable empty : Id.
  Variable tab : table Id.
  Local Notation state := (packing_state policy γ η ρ empty).
  Local Notation hold := (root γ).
  Local Notation receive := (at_pointer tab hold).
  Local Notation read := (checked_read tab).
  Local Notation give := (publish_pointer tab).
  Local Notation worker := (raw_pack policy γ η ρ empty index_value read give).

  Local Notation owns := (at_pointer tab (testable γ tab)).

  (* The continuation can now inspect the returned pointer in C. The
     worker and its transitions agree with the plain pack entry. *)
  Definition checked_packs_using (input : binding Σ loc Id) arity (fn : loc) : iProp Σ :=
    (□ ∀ n args Φ, ⌜length args = arity⌝ -∗
      run (raw_pack policy γ η ρ empty index_value input give) (n,args)
        (λ v, checked v -∗ Φ v) -∗ WP pack_call fn (n,args) {{ Φ }})%I.

  Definition checked_packs := checked_packs_using read.

  Lemma checked_packs_from_total arity fn :
    checked_packs_using (read_pointer tab) arity fn -∗ checked_packs arity fn.
  Proof.
    iIntros "#Hfn !>" (n args Φ Hlen) "H".
    iApply ("Hfn" with "[//]"). iEval (rewrite pack_domain) in "H".
    by iDestruct "H" as "[_ $]".
  Qed.

  Lemma forget_check arity fn :
    checked_packs arity fn -∗ packs policy γ η ρ empty tab arity fn.
  Proof.
    iIntros "#Hfn !>" (n args Φ Hlen) "H".
    iApply ("Hfn" with "[//]"). iApply (run_wand with "H"). by iIntros (v) "$ _".
  Qed.

  Theorem wp_checked arity fn n args loans w :
    length args = arity -> index_value n (Z.of_nat arity) -> covers loans args ->
    checked_packs arity fn -∗ borrowed_list (argument receive) loans -∗ state w None -∗
    WP pack_call fn (n,args.*1) {{ v, borrowed_list (argument receive) loans ∗
      object_post state owns (packing policy empty args.*2 w) v }}.
  Proof.
    iIntros (<- Hn Hcover) "#Hbody Hl Hw".
    iPoseProof (run_pack policy γ η ρ empty index_value (argument receive) read give
      pointer_value receive n args loans w Hn Hcover with "[] [] Hl Hw") as "H".
    - iApply checked_spec.
    - iApply publish_spec.
    - iApply ("Hbody" $! n args.*1 _ with "[]"); first by rewrite length_fmap.
      iApply (run_wand worker with "H"). iIntros (v) "H Hcheck".
      iDestruct "H" as (out) "[Href H]". iDestruct "H" as (after [_ Hstep]) "[Hl Hw]".
      iFrame "Hl". iExists out, after. iSplit; first done.
      destruct out as [x|e]; last by iFrame. iFrame "Hw".
      by iApply (attach_check γ tab (Some x) v with "Href Hcheck").
  Qed.
End Checked.
