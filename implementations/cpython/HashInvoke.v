From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Methods MethodProbe Number HashInteger MethodHash.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields BufferMethods MethodCall MethodDispatch
  ReferenceTemps HashFailure HashSlotFrame HashFinish.

Local Open Scope string_scope.

Definition hash_invoke_expr env f :=
  Call (Val (method_call (hs_calls env)))
    [@{expr} (use{IntOp i32} (Val (hs_unbound f)))%E;
      (use{PtrOp} (Val (hs_func f)))%E; (use{PtrOp} (Val (hs_self f)))%E].

Section Call.
  Context `{!refinedcG Σ}.

  Lemma wp_hash_call {Id} env f p fn (t : method_target Id) (Φ : val -> iProp Σ) :
    has_layout_loc (hs_self f) void* -> has_layout_loc (hs_func f) void* ->
    has_layout_loc (hs_unbound f) (it_layout i32) ->
    fntbl_entry (method_call (hs_calls env)) (method_call_body (hs_calls env)) -∗
    hs_self f ↦ val_of_loc p -∗ hs_func f ↦ val_of_loc fn -∗ hs_unbound f ↦ method_test t -∗
    (hs_self f ↦|void*| -∗ hs_func f ↦ val_of_loc fn -∗ hs_unbound f ↦|it_layout i32| -∗
      WP call_method (hs_calls env) (method_unbound t) fn p {{ Φ }}) -∗
    WP hash_invoke_expr env f {{ Φ }}.
  Proof.
    iIntros (Ha Hb Hu) "Hapi Ha Hb Hu Hnext".
    have Htest : val_to_Z (method_test t) i32 = Some (bool_to_Z (method_unbound t)).
    { apply i2v_bool_Some. }
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_int_local _ _ _ _ _ Hu Htest with "Hu"). iIntros "Hu".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_int _ _ _ _ Hu Htest with "Hu") as "Hu".
    by iApply (wp_call_unbound_noarg _ _ _ _ _ _ Htest with "Hapi (Hnext Ha Hb Hu)").
  Qed.
End Call.

Section Invoke.
  Context `{!refinedcG Σ} {W A S E : Type} `{Countable Id}.
  Variable profile : hash_profile W Id A S E (max_int ssize_t).
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable target_owned : loc -> method_target Id -> iProp Σ.
  Variable class : W -> E -> loc.
  Variable env : hash_symbols.

  Local Notation methods := (hash_methods profile).
  Local Notation finish := (finish_hash (limits profile) (validation profile)).
  Local Notation finish_code :=
    (finish_entries (limits profile) (validation profile) runtime owned class env).

  Definition hash_invoke_entries : iProp Σ :=
    (fntbl_entry (method_call (hs_calls env)) (method_call_body (hs_calls env)) ∗
      invoke_empty_spec methods runtime receiver owned target_owned (hs_calls env) ∗
      drop_target_spec methods runtime target_owned (hs_decref env) ∗ finish_code)%I.

  Definition invoke_continuation p x t w (Φ : val -> iProp Σ) : iProp Σ :=
    (∀ v out after, ⌜chain (invoke_empty methods x t) finish w out after⌝ -∗
       ⌜val_to_Z v ssize_t = Some (encode_result hash_Z (-1) out).1⌝ -∗
       receiver p x -∗ runtime after (encode_result hash_Z (-1) out).2 -∗ Φ v)%I.

  (* The target has already been dropped. Its release preserves any
     exception from the call, and may have changed the runtime state
     observed by validation. *)
  Lemma wps_hash_answer f p x t w out mid v Φ :
    has_layout_loc (hs_result f) void* -> invoke_empty methods x t w out mid ->
    finish_code -∗ receiver p x -∗ answer_value owned out v -∗ runtime mid (pending out) -∗
    slot_idle f -∗ hs_result f ↦ v -∗ hs_value f ↦|it_layout ssize_t| -∗
    invoke_continuation p x t w Φ -∗
    WPs (if{IntOp i32, Some "#3"}:
      BinOp (EqOp i32) PtrOp PtrOp (use{PtrOp} (Val (hs_result f))) (Val NULL_loc)
      then Goto "#13" else Goto "#14") {{ slot_blocks env f, slot_post f Φ }}.
  Proof.
    iIntros (Hr Hcall) "#Hfinish Hp Hanswer Hw Hidle Hr Hh Hnext".
    wps_bind. iApply wp_left_operand. destruct out as [obj|e].
    - iDestruct "Hanswer" as (r ->) "[#Hbounds Howned]".
      iApply (wp_ptr_local _ _ _ Hr with "Hr"). iIntros "Hr".
      iApply (wp_pointer_null with "[]"); first by iApply wp_if_precond_alloc.
      iDestruct (loc_in_bounds_has_alloc_id with "Hbounds") as %[id Hid].
      rewrite bool_decide_false; last by intros ->.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. hash_slot_jump.
      iApply (wps_finish_slot with "Hfinish Howned Hw Hidle Hr Hh"); first done.
      iIntros (rval out after Hfinish Hrval) "Hw".
      iApply ("Hnext" $! rval out after with "[] [] Hp Hw"); last done.
      iPureIntro. by exists (Returned obj), mid.
    - iDestruct "Hanswer" as %->.
      iApply (wp_ptr_local _ _ _ Hr with "Hr"). iIntros "Hr".
      iApply (wp_pointer_null with "[]"); first iApply wp_if_precond_null.
      rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done. hash_slot_jump.
      wps_bind. iApply wp_hash_sentinel. iApply wps_return.
      iPoseProof (forget_pointer _ _ Hr with "Hr") as "Hr". iFrame "Hidle Hr Hh".
      iApply ("Hnext" $! _ (Raised e) mid with "[] [] Hp Hw"); last done.
      iPureIntro. by exists (Raised e), mid.
  Qed.

  Theorem wps_slot_invoke f p x fn t w Φ :
    has_layout_loc (hs_self f) void* -> has_layout_loc (hs_func f) void* ->
    has_layout_loc (hs_unbound f) (it_layout i32) -> recorded_target x t ->
    hash_invoke_entries -∗ receiver p x -∗ target_owned fn t -∗ runtime w None -∗
    hs_self f ↦ val_of_loc p -∗ hs_func f ↦ val_of_loc fn -∗ hs_unbound f ↦ method_test t -∗
    hs_old f ↦|void*| -∗ hs_dst f ↦|void*| -∗
    hs_result f ↦|void*| -∗ hs_value f ↦|it_layout ssize_t| -∗
    invoke_continuation p x t w Φ -∗
    WPs Goto "#2" {{ slot_blocks env f, slot_post f Φ }}.
  Proof.
    iIntros (Ha Hb Hu Htarget) "(#Hentry & #Hcall & #Hdrop & #Hfinish)
      Hp Htarget Hw Ha Hb Hu Ho Hd Hr Hh Hnext".
    hash_slot_jump. wps_bind.
    iApply (wp_hash_call _ _ _ _ _ _ Ha Hb Hu with "Hentry Ha Hb Hu"). iIntros "Ha Hb Hu".
    iPoseProof ("Hcall" with "[] Hp Htarget Hw") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out mid Hcall) "(Hanswer & Hp & Htarget & Hw)".
    iAssert (⌜has_layout_val v void*⌝)%I as %Hv.
    { destruct out as [obj|e].
      - iDestruct "Hanswer" as (q ->) "_". iPureIntro. apply val_of_loc_n_length.
      - iDestruct "Hanswer" as %->. iPureIntro. apply val_of_loc_n_length. }
    iApply (wps_store _ _ _ PtrOp with "Hr"); first done. iIntros (Hr) "Hr".
    iApply (wps_release_local _ _ _ _ _ _ _ Hb with "Hb (Hdrop Htarget Hw)").
    iIntros "Hb H". iDestruct "H" as (after Hdrop) "Hw".
    iApply (wps_hash_answer _ _ _ _ _ _ _ _ _ Hr
      with "Hfinish Hp Hanswer Hw [$Ha $Hb $Ho $Hu $Hd] Hr Hh Hnext").
    by exists mid.
  Qed.
End Invoke.
