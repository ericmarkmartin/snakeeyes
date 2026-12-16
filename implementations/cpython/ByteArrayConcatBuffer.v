From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects BufferExports BufferAccess.
From SnakeEyes.Iris Require Import Contract Ownership BufferExports BufferAccess.
From SnakeEyes.CAPI Require Import Unary BufferLayout BufferAccess.
From SnakeEyes.CPython Require Import ReleaseCode BufferCode BufferGetFrame BufferFillFrame
  BufferOwner ByteArrayViewCode ByteArrayHeap ByteArrayRuntime ByteArrayAcquire ByteArrayOwner
  ByteArrayConcatFrame ByteArrayConcatLength ByteArrayConcatRelease ByteArrayConcatGet
  ByteArrayConcatExport.

Local Open Scope Z_scope.

Section Buffer.
  Context {E : Type}
    `{Countable Id, !objectsG Σ Id, !refinedcG Σ, !ghost_mapG Σ loc (export_view Id loc)}.
  Variable d : bytearray_description Id.
  Variable γ : object_names.
  Variable κ : gname.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable rest : object_heap Id -> option E -> iProp Σ.
  Variable f : array_get_link.
  Local Notation fmt := (fill_fmt (ag_fill f)).
  Local Notation runtime := (array_runtime d γ κ ptr outside rest fmt).
  Local Notation receiver := (array_receiver d γ ptr).
  Local Notation exported := (ac_export d γ κ ptr).
  Implicit Types (yes no Q : iProp Σ).

  Definition ac_buffer_code e :=
    (⌜ac_get e = ag_api f⌝ ∗ array_get_code d f ∗
      ∃ dec check dealloc,
        fntbl_entry (ac_release e) (impl_PyBuffer_Release dec (get_type (ag_get f))) ∗
        fntbl_entry (fn_loc (array_drop_slot d)) impl_bytearray_releasebuffer ∗
        fntbl_entry dec (impl_Py_DECREF dealloc check) ∗
        fntbl_entry check impl_snakeeyes_immortal_bit)%I.

  Lemma ac_buffer_get e h p x w yes no :
    ac_buffer_code e -∗ receiver h x -∗ runtime w None -∗ ac_unused p -∗
    (receiver h x -∗ runtime w None -∗ exported p x -∗ yes) -∗
    ac_acquire e h p yes no.
  Proof.
    iIntros "(%Hapi & Hget & _) Hh Hw Hp Hnext".
    iDestruct (known_array with "Hh Hw") as %(_ & Hx & _).
    iPoseProof (reuse_unused with "Hp") as "Hp".
    iPoseProof (wp_array_get_valid d γ κ ptr outside rest f (λ _ _ _ _, True)
      (λ _ _ _ _, False) h p (i2v 0 i32) x 0 w eq_refl eq_refl
      with "Hget Hh Hp Hw") as "Hcall".
    rewrite /ac_acquire Hapi. iApply (wp_wand with "Hcall").
    iIntros (v) "(%out & %Hv & Hh & %after & %Hacquire & Hw & Hview)".
    destruct (array_valid_acquire d _ _ x 0 _ _ _ Hx eq_refl Hacquire)
      as (i & -> & Hprovider & Hcontent & ->).
    iExists 0. iSplit; first done. rewrite bool_decide_false; last naive_solver.
    iApply ("Hnext" with "Hh Hw"). iExists i. by iFrame.
  Qed.

  Lemma ac_buffer_close e p x w err Q :
    array_member d x = true -> 0 ≤ array_length d x ->
    ac_buffer_code e -∗ root γ x -∗ exported p x -∗ runtime w err -∗
    (root γ x -∗ runtime w err -∗ Q) -∗ ac_close e p Q.
  Proof.
    iIntros (Hx Hlen) "(_ & Hget & Hdrop) Hroot Hview Hw Hnext".
    iDestruct "Hget" as "(_ & _ & Htype & _)".
    iDestruct "Hdrop" as (dec check dealloc) "(Hrelease & Hslot & Hdec & Hcheck)".
    iPoseProof (wp_array_owner_release d γ κ ptr outside rest fmt x
      with "Hrelease Htype Hslot Hdec Hcheck") as "#Hcall".
    iDestruct (ac_export_length with "Hview") as "[Hlen Hrestore]".
    iApply (ac_active with "Hlen"); first lia. iIntros "Hlen".
    iDestruct ("Hrestore" with "Hlen") as (i [Howner Hcontents]) "[Hfields Hticket]".
    iCombine "Hroot Hw" as "Hw".
    iEval (rewrite (keep_array_owner d γ κ ptr outside rest fmt x)) in "Hw".
    iPoseProof ("Hcall" $! p i w err with "[$Hfields $Hticket] Hw") as "Hrun".
    { by rewrite /registration /= Howner. }
    iApply (wp_wand with "Hrun"). iIntros (v) "(Hp & %after & %Hrelease & Hw)".
    destruct Hrelease as (next & Hhook & [->|[_ []]]).
    rewrite /release_hook /array_owner_model /array_model /= Howner Hx in Hhook. subst next.
    iEval (rewrite -(keep_array_owner d γ κ ptr outside rest fmt x)) in "Hw".
    iDestruct "Hw" as "[Hroot Hw]". iSplitL "Hp"; first by iApply reuse_view.
    by iApply ("Hnext" with "Hroot Hw").
  Qed.
End Buffer.
