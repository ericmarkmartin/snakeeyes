From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import GC.
From SnakeEyes.CAPI Require Import Status Stack GC.
From SnakeEyes.CPython Require Import GCInterpreter GCLinkFields GCControlCode GCControlState.
From SnakeEyes.Examples.GC Require Import Proof.

Local Open Scope string_scope.

Definition control_body e op :=
  match op with
  | Enable => impl_PyGC_Enable (get_state e)
  | Disable => impl_PyGC_Disable (get_state e)
  | Query => impl_PyGC_IsEnabled (get_state e)
  end.
Definition update_body e (on : bool) := control_body e (if on then Enable else Disable).

(* The two generated setters differ only in the constant written. *)
Lemma update_code e on :
  let fn := update_body e on in
  f_args fn = [] /\ f_local_vars fn = [("old_state", it_layout i32); ("gcstate", void*)] /\
  f_init fn = "#0" /\ f_code fn !! "#0" = Some (
    "gcstate" <-{PtrOp} Call (Val (get_state e)) [];
    "old_state" <-{IntOp i32}
      use{IntOp i32} ((!{PtrOp} ("gcstate")) at{struct__gc_runtime_state} "enabled");
    (!{PtrOp} ("gcstate")) at{struct__gc_runtime_state} "enabled" <-{IntOp i32}
      i2v (bool_code on) i32;
    Return (use{IntOp i32} ("old_state")))%E.
Proof. by destruct on. Qed.

Section Settings.
  Context `{!refinedcG Σ}.
  Variable e : control_env.
  Variable t interp : loc.

  Lemma wp_update_setting api old on :
    fntbl_entry api (update_body e on) -∗ state_entries e -∗
    gc_context e t interp -∗ switch_cell interp old -∗
    WP Call (Val api) [] {{ v, ⌜val_to_Z v i32 = Some (bool_code old)⌝ ∗
       gc_context e t interp ∗ switch_cell interp on }}.
  Proof.
    iIntros "Hfn Hstate Hctx Hcell".
    destruct (update_code e on) as (Hargs & Hlocals & Hinit & Hcode).
    iApply (wp_call (val_of_loc api) [] with "Hfn"); first apply val_to_of_loc.
    - rewrite Hargs. constructor.
    - rewrite Hargs Hlocals Hinit. iNext. iIntros (args locals _) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hargs") as %->.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|b [|a [|? ?]]]; try discriminate. simpl.
      iDestruct "Hlocals" as "(Hb & Ha & _)".
      iExists (λ v, (b ↦|it_layout i32| ∗ a ↦|void*| ∗
        ⌜val_to_Z v i32 = Some (bool_code old)⌝ ∗ gc_context e t interp ∗ switch_cell interp on)%I).
      iSplitL; last by iIntros (v) "(Hb & Ha & Hpost)"; iFrame.
      iApply wps_goto; [by rewrite lookup_fmap Hcode|iNext].
      rewrite /subst_stmt /subst_l /subst /=.
      iApply (wps_prepare_state with "Hstate Hctx Ha"). iIntros (Ha) "Ha #Hread Hctx".
      wps_bind. iApply (wp_signed_cell with "Hread Ha Hcell"). iIntros (v Hv) "Ha Hcell".
      iApply (wps_store _ _ _ (IntOp i32) with "Hb"); first exact (val_to_Z_length _ _ _ Hv).
      iIntros (Hb) "Hb".
      have Hon : val_to_Z (i2v (bool_code on) i32) i32 = Some (bool_code on) by destruct on.
      iApply (wps_signed_cell _ _ _ _ _ _ _ _ _ Hon with "Hread Ha Hcell").
      iIntros "Ha Hcell". wps_bind. iApply (wp_int_local _ _ _ _ _ Hb Hv with "Hb").
      iIntros "Hb". iApply wps_return.
      iPoseProof (forget_int _ _ _ _ Hb Hv with "Hb") as "Hb".
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha". by iFrame.
  Qed.

  Lemma wp_query_setting api old :
    fntbl_entry api (control_body e Query) -∗ state_entries e -∗
    gc_context e t interp -∗ switch_cell interp old -∗
    WP Call (Val api) [] {{ v, ⌜val_to_Z v i32 = Some (bool_code old)⌝ ∗
       gc_context e t interp ∗ switch_cell interp old }}.
  Proof.
    iIntros "Hfn Hstate Hctx Hcell".
    iApply (wp_gc_local _ _ "gcstate" with "Hfn"); [done|done|done|].
    iIntros (a) "Ha". iApply wps_goto; [by rewrite /pointer_blocks lookup_fmap /=|iNext].
    rewrite /subst_stmt /subst_l /subst /=.
    iApply (wps_prepare_state with "Hstate Hctx Ha"). iIntros (Ha) "Ha #Hread Hctx".
    wps_bind. iApply (wp_signed_cell with "Hread Ha Hcell"). iIntros (v Hv) "Ha Hcell".
    iApply wps_return. iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha". by iFrame.
  Qed.

  Context {W E : Type}.
  Variable rest : bool -> W -> option E -> iProp Σ.

  (* Only the enabled field changes. A collection may already be in
     progress, and the exception indicator need not be clear. *)
  Definition gc_runtime (s : gc_state W) err : iProp Σ :=
    (gc_context e t interp ∗ switch_cell interp (enabled s) ∗
     rest (collecting s) (payload s) err)%I.

  Lemma wp_control_setting op api (s : gc_state W) :
    fntbl_entry api (control_body e op) -∗ state_entries e -∗
    gc_context e t interp -∗ switch_cell interp (enabled s) -∗
    WP Call (Val api) [] {{ v, ⌜val_to_Z v i32 = Some (bool_code (enabled s))⌝ ∗
       gc_context e t interp ∗ switch_cell interp (enabled (switch op s)) }}.
  Proof.
    destruct op.
    - apply (wp_update_setting api (enabled s) true).
    - apply (wp_update_setting api (enabled s) false).
    - apply wp_query_setting.
  Qed.

  Theorem wp_gc_control op api :
    fntbl_entry api (control_body e op) -∗ state_entries e -∗ control_api gc_runtime op api.
  Proof.
    iIntros "#Hfn #Hstate !>" (s err) "(Hctx & Hcell & Hrest)".
    iPoseProof (wp_control_setting op api s with "Hfn Hstate Hctx Hcell") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "(%Hv & Hctx & Hcell)".
    iExists (enabled s). iFrame "Hctx Hcell". destruct op; by iFrame.
  Qed.

  Theorem wp_control_client op client api :
    fntbl_entry client (control_client op api) -∗ fntbl_entry api (control_body e op) -∗
    state_entries e -∗ control_api gc_runtime op client.
  Proof.
    iIntros "Hclient Hfn Hstate". iApply (wp_switch with "Hclient").
    by iApply (wp_gc_control with "Hfn Hstate").
  Qed.
End Settings.
