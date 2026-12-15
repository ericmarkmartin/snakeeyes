From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Search.
From SnakeEyes.CAPI Require Import Binary Stack.
From SnakeEyes.CPython Require Import Fields SizeDispatch TruthOps SearchCode SearchFrame.

Local Open Scope string_scope.

Lemma contains_layouts :
  ly_size struct_sequence = 80%nat /\
  offset_of (sl_members struct__typeobject) "tp_as_sequence" = Some 104%nat /\
  offset_of (sl_members struct_sequence) "sq_contains" = Some 56%nat.
Proof. done. Qed.

Section Dispatch.
  Context `{!refinedcG Σ}.

  Definition contains_fields p t m target : iProp Σ :=
    (object_type p t ∗ methods SeqMethods t m ∗ nullable_method m struct_sequence "sq_contains" target)%I.

  Definition contains_result it (Φ : val -> iProp Σ) (v : val) : iProp Σ :=
    (∃ n, ⌜val_to_Z v it = Some n /\ n ∈ i32⌝ ∗
      ∀ r, ⌜val_to_Z r i32 = Some n⌝ -∗ Φ r)%I.

  Definition contains_path iter p q (target : option addr) Φ : iProp Σ :=
    match target with
    | Some slot => WP call_pair (fn_loc slot) p q {{ contains_result i32 Φ }}
    | None => WP call_iter_search iter p q Contains {{ contains_result i64 Φ }}
    end%I.

  (* The signed narrowing on this path is valid for -1, 0 and 1.
     Its range proof comes from the search relation. *)
  Lemma wps_iter_contains get iter f p q (Φ : val -> iProp Σ) :
    has_layout_loc (cseq f) void* -> has_layout_loc (cobj f) void* ->
    cseq f ↦ val_of_loc p -∗ cobj f ↦ val_of_loc q -∗
    cwide f ↦|it_layout i64| -∗ cnarrow f ↦|it_layout i32| -∗ ctable f ↦|void*| -∗
    contains_path iter p q None Φ -∗
    WPs Goto "#3" {{ contains_blocks get iter f, contains_post f Φ }}.
  Proof.
    iIntros (Ha Hb) "Ha Hb Hr Hs Hm Hcall". contains_jump. contains_jump.
    wps_bind. iApply (wp_iter_args _ _ _ _ _ Contains _ Ha Hb with "Ha Hb").
    iIntros "Ha Hb". iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (n [Hv Hn]) "Hnext".
    iApply (wps_store _ _ _ (IntOp i64) with "Hr"); first exact (val_to_Z_length _ _ _ Hv).
    iIntros (Hr) "Hr". wps_bind. wp_bind.
    iApply (wp_int_local _ _ _ _ _ Hr Hv with "Hr"). iIntros "Hr".
    iApply (wp_integer_cast _ _ n); [done|done|]. iIntros (u Hu).
    iApply wps_return. iPoseProof (forget_int _ _ _ _ Hr Hv with "Hr") as "Hr".
    iSplitL "Ha Hb Hr Hs Hm"; first by iFrame. by iApply "Hnext".
  Qed.

  Lemma wps_contains_slot get iter f p q m slot (Φ : val -> iProp Σ) :
    has_layout_loc (cseq f) void* -> has_layout_loc (cobj f) void* ->
    has_layout_loc (ctable f) void* ->
    cseq f ↦ val_of_loc p -∗ cobj f ↦ val_of_loc q -∗ cwide f ↦|it_layout i64| -∗
    cnarrow f ↦|it_layout i32| -∗ ctable f ↦ val_of_loc m -∗
    nullable_method m struct_sequence "sq_contains" (Some slot) -∗
    (nullable_method m struct_sequence "sq_contains" (Some slot) -∗
      contains_path iter p q (Some slot) Φ) -∗
    WPs Goto "#2" {{ contains_blocks get iter f, contains_post f Φ }}.
  Proof.
    iIntros (Ha Hb Hm) "Ha Hb Hr Hs Hm Hmethod Hnext".
    iDestruct "Hmethod" as "[%Hnone|Hfield]"; first by destruct Hnone.
    iPoseProof (read_local (ctable f) m Hm) as "#Hlocal".
    iPoseProof (read_field _ _ _ struct_sequence "sq_contains" (fn_loc slot)
      ltac:(by eexists) with "Hlocal") as "#Hread".
    contains_jump. wps_bind. iApply wp_call_bind.
    iApply ("Hread" with "[$Hm $Hfield]"). iIntros "[Hm Hfield]".
    iApply (wp_last_pointer _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_last_pointer _ _ _ Hb with "Hb"). iIntros "Hb".
    iPoseProof (forget_pointer _ _ Hm with "Hm") as "Hm".
    iPoseProof ("Hnext" with "[Hfield]") as "Hcall"; first by iRight.
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (n [Hv _]) "Hnext".
    iApply (wps_store _ _ _ (IntOp i32) with "Hs"); first exact (val_to_Z_length _ _ _ Hv).
    iIntros (Hs) "Hs". wps_bind.
    iApply (wp_int_local _ _ _ _ _ Hs Hv with "Hs"). iIntros "Hs".
    iApply wps_return. iPoseProof (forget_int _ _ _ _ Hs Hv with "Hs") as "Hs".
    iSplitL "Ha Hb Hr Hs Hm"; first by iFrame. by iApply "Hnext".
  Qed.

  (* The receiver's header and method table are returned before either
     callback. Their contents may change while that code runs. *)
  Theorem wp_contains_dispatch api get iter p q t m target (Φ : val -> iProp Σ) :
    fntbl_entry api (impl_PySequence_Contains get iter) -∗
    fntbl_entry get impl_Py_TYPE -∗ contains_fields p t m target -∗
    (contains_fields p t m target -∗ contains_path iter p q target Φ) -∗
    WP call_pair api p q {{ Φ }}.
  Proof.
    iIntros "Hapi #Hget (Htype & Htable & Hmethod) Hnext".
    iApply (wp_contains_frame with "Hapi"). iIntros (f Ha Hb) "Ha Hb Hr Hs Hm".
    iPoseProof (read_table SeqMethods get _ p t m Ha with "Hget") as "#Hread".
    contains_jump. wps_bind. iApply ("Hread" with "[$Ha $Htype $Htable]").
    iIntros "((Ha & Htype) & Htable)".
    iApply (wps_store _ _ _ PtrOp with "Hm"); first apply val_of_loc_n_length.
    iIntros (Hm) "Hm". wps_bind. iPoseProof (read_local _ m Hm) as "#Hlocal".
    iApply (wp_has_method _ _ _ struct_sequence "sq_contains" target
      with "Hlocal Hm Hmethod"); first by eexists.
    iIntros "Hm Hmethod". destruct target as [slot|].
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iApply (wps_contains_slot _ _ _ _ _ _ _ _ Ha Hb Hm with "Ha Hb Hr Hs Hm Hmethod").
      iIntros "Hmethod". by iApply ("Hnext" with "[$Htype $Htable $Hmethod]").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      iPoseProof (forget_pointer _ _ Hm with "Hm") as "Hm".
      by iApply (wps_iter_contains _ _ _ _ _ _ Ha Hb
        with "Ha Hb Hr Hs Hm (Hnext [$Htype $Htable $Hmethod])").
  Qed.
End Dispatch.
