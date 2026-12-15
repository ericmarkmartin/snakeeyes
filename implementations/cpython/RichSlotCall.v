From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Methods.
From SnakeEyes.CAPI Require Import Unary Stack PointerArray Reference.
From SnakeEyes.CPython Require Import ReferenceWrappers ReferenceTemps MethodDispatch
  RichSlotCode RichSlotFrame RichSlotStack RichSlotModel VectorUnboundFrame VectorUnbound.

Local Open Scope string_scope.

Definition rs_call env f :=
  (Call (Val (rs_unbound env))
    [@{expr} use{PtrOp} (Val (rs_thread f)); use{IntOp i32} (Val (rs_flag f));
      use{PtrOp} (Val (rs_fun f)); &(Val (rs_stack f));
      UnOp (CastOp (IntOp i64)) (IntOp i32) (i2v 2 i32)])%E.

Section Call.
  Context {W S E : Type} `{Countable Id, !refinedcG Σ}.
  Variable methods : method_model W Id S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable target_owned : loc -> method_target Id -> iProp Σ.
  Variable env : rich_slot_symbols.

  (* The vectorcall primitive receives a positional array and NULL
     kwnames. The skipped receiver is writable scratch only for bound
     methods. It must be restored even on a callback exception. *)
  Definition rs_vector_spec vector t : iProp Σ :=
    (□ ∀ fn target stack p q x y w raw,
      ⌜recorded_target x target⌝ -∗
      ⌜val_to_Z raw u64 = Some (method_count 2 (method_unbound target))⌝ -∗
      comparison_cells stack p q (method_unbound target) -∗
      receiver p x -∗ receiver q y -∗ target_owned fn target -∗ runtime w None -∗
      WP call_vector_tstate vector t fn (method_vector stack (method_unbound target)) raw {{ v,
        comparison_cells stack p q (method_unbound target) ∗
        receiver p x ∗ receiver q y ∗ target_owned fn target ∗
        object_post runtime owned (invoke_target methods [y] target w) v }})%I.

  Lemma wp_rs_call f vector t fn target p q x y w (Φ : val -> iProp Σ) :
    rs_layout f -> recorded_target x target ->
    fntbl_entry (rs_unbound env) (impl_vectorcall_unbound vector) -∗
    rs_vector_spec vector t -∗
    rs_thread f ↦ val_of_loc t -∗ rs_fun f ↦ val_of_loc fn -∗ rs_flag f ↦ method_test target -∗
    pointer_array (rs_stack f) 1 [p; q] -∗ receiver p x -∗ receiver q y -∗
    target_owned fn target -∗ runtime w None -∗
    (∀ v, rs_thread f ↦|void*| -∗ rs_fun f ↦ val_of_loc fn -∗
       rs_flag f ↦|it_layout i32| -∗ rs_stack f ↦|mk_array_layout void* 2| -∗
       receiver p x -∗ receiver q y -∗ target_owned fn target -∗
       object_post runtime owned (invoke_target methods [y] target w) v -∗ Φ v) -∗
    WP rs_call env f {{ Φ }}.
  Proof.
    iIntros ((_ & _ & _ & _ & Hf & Ht & Hu & _) Htarget) "#Hfn #Hvector
      Ht Hf Hu Hstack Hp Hq Htarget Hw Hnext".
    have Hflag : val_to_Z (method_test target) i32 = Some (bool_to_Z (method_unbound target)).
    { apply i2v_bool_Some. }
    rewrite /rs_call. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ht with "Ht"). iIntros "Ht".
    iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht".
    iApply (wp_int_local _ _ _ _ _ Hu Hflag with "Hu"). iIntros "Hu".
    iPoseProof (forget_int _ _ _ _ Hu Hflag with "Hu") as "Hu".
    iApply (wp_ptr_local _ _ _ Hf with "Hf"). iIntros "Hf". iApply @wp_value; first done.
    iApply (wp_cast_int _ _ (i2v 2 i64) 2); [done|done|]. iNext.
    iDestruct (loan_comparison_cells _ p q (method_unbound target) with "Hstack")
      as "(#Hbounds & Hcells & Hclose)".
    iApply (wp_vectorcall_unbound _ _ _ _ _ _ _ _ 2 _ Hflag with "Hfn Hbounds"); [done|done|].
    iIntros (raw Hraw).
    iPoseProof ("Hvector" $! fn target _ p q x y w raw with
      "[] [] Hcells Hp Hq Htarget Hw") as "Hcall"; try done.
    iApply (wp_wand with "Hcall"). iIntros (v) "(Hcells & Hp & Hq & Htarget & Hout)".
    by iApply ("Hnext" with "Ht Hf Hu (Hclose Hcells) Hp Hq Htarget Hout").
  Qed.

  Lemma wps_rs_cleanup f fn target y w v Φ :
    has_layout_loc (rs_fun f) void* ->
    drop_target_spec methods runtime target_owned (rs_drop env) -∗
    rs_fun f ↦ val_of_loc fn -∗ rs_res f ↦|void*| -∗ target_owned fn target -∗
    object_post runtime owned (invoke_target methods [y] target w) v -∗
    (rs_fun f ↦|void*| -∗ rs_res f ↦|void*| -∗
      object_post runtime owned (cleanup (drop_target methods) target
        (invoke_target methods [y] target) w) v -∗ Φ v) -∗
    WPs (Val (rs_res f) <-{PtrOp} Val v;
      expr: release_local (rs_drop env) (rs_fun f);
      Return (use{PtrOp} (Val (rs_res f)))) {{ rs_blocks env f, Φ }}.
  Proof.
    iIntros (Hf) "#Hdrop Hf Hr Htarget Hpost Hnext".
    iDestruct "Hpost" as (out mid Hrun) "Hnew".
    iAssert (∃ r, ⌜val_to_loc v = Some r⌝ ∗ runtime mid (pending out) ∗
       (∀ after, runtime after (pending out) -∗ new_ref_result runtime owned out after v))%I
      with "[Hnew]" as (r Hv) "[Hw Hrestore]".
    { destruct out as [z|e].
      - iDestruct "Hnew" as "[Href Hw]". iDestruct "Href" as (r [Hv Hnz]) "Hz".
        iExists r. iSplit; first done. iFrame. iIntros (after) "$". iExists r. by iFrame.
      - iDestruct "Hnew" as "[%Hv Hw]". iExists NULL_loc. iSplit; first done.
        iFrame. by iIntros (after) "$". }
    iApply (wps_store _ _ _ PtrOp with "Hr"); first exact (val_to_loc_length _ (ex_intro _ _ Hv)).
    iIntros (Hr) "Hr".
    iApply (wps_release_local _ _ _ _ _ _ _ Hf with "Hf (Hdrop Htarget Hw)").
    iIntros "Hf Hafter". iDestruct "Hafter" as (after Hdrop) "Hw". wps_bind.
    iApply (wp_reference_load _ _ _ _ Hr Hv with "Hr"). iIntros "Hr".
    iPoseProof (forget_reference _ _ _ Hr Hv with "Hr") as "Hr".
    iApply wps_return. iApply ("Hnext" with "Hf Hr").
    iExists out, after. iSplit; first by iPureIntro; exists mid.
    by iApply "Hrestore".
  Qed.

  Lemma wps_rs_ready f vector t fn target p q x y w Φ :
    rs_layout f -> recorded_target x target ->
    fntbl_entry (rs_unbound env) (impl_vectorcall_unbound vector) -∗ rs_vector_spec vector t -∗
    drop_target_spec methods runtime target_owned (rs_drop env) -∗
    rs_self f ↦ val_of_loc p -∗ rs_other f ↦ val_of_loc q -∗ rs_op f ↦|it_layout i32| -∗
    rs_thread f ↦ val_of_loc t -∗ rs_fun f ↦ val_of_loc fn -∗ rs_flag f ↦ method_test target -∗
    rs_res f ↦|void*| -∗ rs_stack f ↦|mk_array_layout void* 2| -∗
    receiver p x -∗ receiver q y -∗ target_owned fn target -∗ runtime w None -∗
    (∀ v, receiver p x -∗ receiver q y -∗
       object_post runtime owned (rs_ready methods y x target w) v -∗ Φ v) -∗
    WPs Goto "#3" {{ rs_blocks env f, rs_post f Φ }}.
  Proof.
    iIntros (Hl Htarget) "#Hfn #Hvector #Hdrop Ha Hb Hc Ht Hf Hu Hr Hstack
      Hp Hq Htarget Hw Hnext".
    have [Ha [Hb [_ [_ [Hf _]]]]] := Hl.
    rich_slot_jump. rich_slot_jump.
    iApply (wps_pair_init _ _ _ _ _ _ _ _ Ha Hb with "Hstack Ha Hb").
    iIntros "Hstack Ha Hb". wps_bind.
    iApply (wp_rs_call _ _ _ _ _ _ _ _ _ _ _ Hl Htarget with
      "Hfn Hvector Ht Hf Hu Hstack Hp Hq Htarget Hw").
    iIntros (v) "Ht Hf Hu Hstack Hp Hq Htarget Hout".
    iApply (wps_rs_cleanup _ _ _ _ _ _ _ Hf with "Hdrop Hf Hr Htarget Hout").
    iIntros "Hf Hr Hout". iFrame. by iApply ("Hnext" with "Hp Hq Hout").
  Qed.
End Call.
