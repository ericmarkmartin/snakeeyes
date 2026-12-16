From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Indexed Construction
  SequenceStorage BuilderProfile Packing PackIndex RepeatCall.
From SnakeEyes.Iris Require Import ArgumentList Ownership Methods BuilderArray
  PackState PackAccess.
From SnakeEyes.CAPI Require Import Unary Indexed Ssize Stack Reference Array Binding
  TuplePack PackIndex HandleTable HandleDrop RootPointer ArrayBorrow PackChecked.
From SnakeEyes.Examples.TuplePack Require Import Code Proof.

Section Projection.
  Context `{Countable Id, !Infinite Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_mapG Σ Id (sequence_entry Id), !ghost_varG Σ (option Id)}.
  Variable policy : builder_profile Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Variable empty : Id.
  Variable tab : table Id.
  Local Notation state := (packing_state policy γ η ρ empty).
  Local Notation model := (arrays (builder_model policy)).
  Local Notation alive := (λ w, Objects.live (sequence_heap w)).
  Local Notation packs := (checked_packs policy γ η ρ empty tab 2%nat).
  Local Notation getter := (builder_borrow policy γ η ρ TuplePayload).
  Local Notation hold := (root γ).
  Local Notation owns := (at_pointer tab (testable γ tab)).
  Local Notation recv := (at_pointer tab hold).
  Local Notation ptr := (address tab).

  Lemma wp_repeat_checked client api x w :
    fntbl_entry client (impl_client_repeat api) -∗ packs api -∗
    hold x -∗ state w None -∗
    WP call_ptr client (ptr x) {{ v, hold x ∗
      object_post state owns (packing policy empty [x;x] w) v }}.
  Proof.
    iIntros "Hfn Hbody Hx Hw". iApply (wp_repeat_call with "Hfn").
    iPoseProof (wp_checked policy γ η ρ empty tab 2%nat api (i2v 2 ssize_t)
      [(ptr x,x);(ptr x,x)] [(ptr x,x)] w eq_refl eq_refl (covers_twice _)
      with "Hbody [Hx] Hw") as "H".
    - rewrite /borrowed_list /= right_id. by iApply live_pointer.
    - iApply (wp_wand with "H"). iIntros (v) "[[Hx _] $]". by iApply live_pointer.
  Qed.

  Theorem wp_project_graph client make get retain drop api x i n w :
    index_value i n ->
    let out := answer policy empty [x;x] w n in
    let after := (predict policy empty [x;x] w).2 in
    fntbl_entry client (impl_client_project get drop retain make) -∗
    fntbl_entry make (impl_client_repeat api) -∗ packs api -∗
    borrows tab getter get -∗ promotes γ tab retain -∗ drops γ tab drop -∗
    hold x -∗ state w None -∗
    WP call_index client (ptr x) i {{ v,
      ⌜val_to_loc v = Some (outcome_pointer tab out)⌝ ∗
      hold x ∗ success_refs hold out ∗ state after (pending out) }}.
  Proof.
    iIntros (Hi out after) "Hfn Hmake Hpack Hget Hretain Hdrop Hx Hw".
    iPoseProof (wp_repeat_checked make api x w with "Hmake Hpack Hx Hw") as "Hmake".
    iPoseProof (borrow_api γ tab getter model state alive owns TupleBorrow get eq_refl
      with "[] Hget") as "Hget"; first iApply packed_borrow.
    iPoseProof (promotion_api γ tab state alive retain with "[] Hretain") as "Hretain";
      first iApply packed_promote.
    iPoseProof (drop_api γ tab state drop with "[] Hdrop") as "Hdrop";
      first iApply packed_drop.
    have Hview := visible policy empty [x;x] w ltac:(done).
    iPoseProof (wp_project model state recv owns alive (λ _, ptr) no_change (hold x)
      (packing policy empty [x;x]) [x;x] client make get retain drop (ptr x) i n w Hi Hview
      with "Hfn Hmake Hget Hretain Hdrop []") as "H"; first iApply testable_loan.
    iApply (wp_wand with "H"). iIntros (v) "[Hx H]".
    iDestruct "H" as (res final Hstep) "H".
    apply (exact_projection policy empty [x;x] w n) in Hstep as [-> ->].
    iEval (rewrite returned_pointer) in "H". iDestruct "H" as "(%Hv & Hr & Hw)".
    iFrame "Hx Hw". iSplit; first done.
    unfold out. destruct (answer policy empty [x;x] w n); last done.
    iDestruct "Hr" as "[$ _]".
  Qed.
End Projection.
