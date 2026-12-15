From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Calls Comparison.
From SnakeEyes.CAPI Require Import Unary Branch Stack Reference Calls.
From SnakeEyes.CPython Require Import ReferenceWrappers Thread
  CompareFrame CompareIdentity CompareEnter.

Local Open Scope string_scope.

Section Compare.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : comparison_model W O E.
  Variable runtime nested : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable env : compare_symbols.
  Variable t : loc.
  Variable entered : iProp Σ.

  (* The internal do_richcompare runs after successful recursion
     entry. It does not have the identity shortcut of the bool API. *)
  Definition cmp_dispatch_spec : iProp Σ :=
    (□ ∀ p q i x y op w, ⌜val_to_Z i i32 = Some (comparison_code op)⌝ -∗
      receiver p x -∗ receiver q y -∗ nested w None -∗
      WP Call (Val (cmp_dispatch env)) [Val t; Val p; Val q; Val i] {{ v,
        receiver p x ∗ receiver q y ∗
        object_post nested owned (comparison_body model op x y w) v }})%I.

  Definition cmp_helpers : iProp Σ :=
    (thread_get runtime (cmp_thread env) t ∗
      cmp_enter_spec model runtime nested env t entered ∗
      cmp_leave_spec runtime nested env t entered ∗ cmp_dispatch_spec)%I.

  (* No C operation may inspect or alter the result while leaving
     recursion. In particular both supported NULL encodings survive. *)
  Lemma wps_cmp_leave f out after v Φ :
    has_layout_loc (cf_extra f) void* ->
    cmp_leave_spec runtime nested env t entered -∗ entered -∗
    new_ref_result nested owned out after v -∗
    cf_result f ↦|void*| -∗ cf_extra f ↦ val_of_loc t -∗
    (cf_result f ↦|void*| -∗ cf_extra f ↦|void*| -∗
       new_ref_result runtime owned out after v -∗ Φ v) -∗
    WPs (Val (cf_result f) <-{PtrOp} Val v;
         expr: (Call (Val (cmp_leave env)) [@{expr} use{PtrOp} (Val (cf_extra f)) ]);
         Return (use{PtrOp} (Val (cf_result f)))) {{ cmp_blocks env f, Φ }}.
  Proof.
    iIntros (Ht) "#Hleave Hentered Hnew Hr Ht Hnext".
    iAssert (∃ r, ⌜val_to_loc v = Some r⌝ ∗
      nested after (pending out) ∗
      (runtime after (pending out) -∗ new_ref_result runtime owned out after v))%I
      with "[Hnew]" as (r Hv) "[Hw Hrestore]".
    { destruct out as [z|e].
      - iDestruct "Hnew" as "[Href Hw]". iDestruct "Href" as (r [Hv Hnz]) "Hz".
        iExists r. iSplit; first done. iFrame. iIntros "$". iExists r. by iFrame.
      - iDestruct "Hnew" as "[%Hv Hw]". iExists NULL_loc. iSplit; first done.
        iFrame. by iIntros "$". }
    iApply (wps_store _ _ _ PtrOp with "Hr"); first exact (val_to_loc_length _ (ex_intro _ _ Hv)).
    iIntros (Hr) "Hr". wps_bind.
    iApply (wp_call_pointer _ _ _ _ Ht with "Ht"). iIntros "Ht".
    iApply (wp_wand with "(Hleave Hentered Hw)"). iIntros (u) "Hw".
    iApply wps_exprs. iApply step_fupd_intro; first done. iModIntro.
    wps_bind. iApply (wp_reference_load _ _ _ _ Hr Hv with "Hr"). iIntros "Hr".
    iPoseProof (forget_reference _ _ _ Hr Hv with "Hr") as "Hr".
    iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht".
    iApply wps_return. by iApply ("Hnext" with "Hr Ht (Hrestore Hw)").
  Qed.

  Theorem wp_PyObject_RichCompare api :
    cmp_inputs runtime receiver -∗ cmp_helpers -∗ fntbl_entry api (compare_body env) -∗
    comparison_spec runtime receiver owned model Rich api.
  Proof.
    iIntros "#Hlive (#Hget & #Henter & #Hleave & #Hdispatch) #Hfn !>".
    iIntros (p q i x y op w Hi) "Hp Hq Hw".
    iDestruct ("Hlive" with "Hp Hq Hw") as "#[Hbp Hbq]".
    iApply (wp_compare_frame _ "tstate" void* _ _ _ _ op with "Hfn"); [done|done|done|done|].
    iIntros (f Hl) "Hargs Hr Ht".
    iApply (wps_cmp_enter _ _ _ env _ _ _ _ _ _ _ _ _ Hl Hi with
      "Hget Henter Hbp Hbq Hw Hargs Hr Ht"). iSplit.
    - iIntros (e after Hfail) "Hw". iFrame "Hp Hq". iExists (Raised e), after.
      iSplit; first by iPureIntro; apply RecursionError.
      iFrame. iPureIntro. apply val_to_of_loc.
    - iIntros (mid Henter) "Htoken Hw (Ha & Hb & Hc) Hr Ht".
      have [Ha [Hb [Hc [_ Ht]]]] := Hl.
      compare_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Ht with "Ht"). iIntros "Ht".
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
      iApply (wp_int_local _ _ _ _ _ Hc Hi with "Hc"). iIntros "Hc".
      iDestruct (cf_close_args _ _ _ _ _ _ Hl Hi with "[$Ha $Hb $Hc]") as "(Ha & Hb & Hc)".
      iPoseProof ("Hdispatch" $! p q i x y op mid with "[] Hp Hq Hw") as "Hcall"; first done.
      iApply (wp_wand with "Hcall"). iIntros (v) "(Hp & Hq & Hout)".
      iDestruct "Hout" as (out after Hbody) "Hresult".
      iApply (wps_cmp_leave _ _ _ _ _ Ht with "Hleave Htoken Hresult Hr Ht").
      iIntros "Hr Ht Hresult". iFrame "Ha Hb Hc Hr Ht Hp Hq".
      iExists out, after. iFrame. iPureIntro.
      eapply CompareSlots; first exact Henter. exact Hbody.
  Qed.
End Compare.
