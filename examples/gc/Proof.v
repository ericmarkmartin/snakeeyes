From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import GC.
From SnakeEyes.CAPI Require Import Status Unary Nullary Forward GC Stack CheckedPointer Ssize Branch.
From SnakeEyes.Examples.GC Require Import Code.

Definition control_client op :=
  match op with
  | Enable => impl_client_enable
  | Disable => impl_client_disable
  | Query => impl_client_enabled
  end.

Definition observe_client field :=
  match field with IsTracked => impl_client_tracked | IsFinalized => impl_client_finalized end.

Definition tracking_client (on : bool) :=
  if on then impl_client_track else impl_client_untrack.

Section Clients.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable runtime : gc_state W -> option E -> iProp Σ.
  Variable run_cycle : cycle W.
  Variable model : gc_model W O.
  Variable receiver drained : loc -> O -> iProp Σ.
  Variable relinkable : bool -> loc -> O -> iProp Σ.

  Lemma wp_switch op client api :
    fntbl_entry client (control_client op api) -∗ control_api runtime op api -∗
    control_api runtime op client.
  Proof.
    iIntros "#Hfn #Hapi !>" (s err) "Hs".
    destruct op; iApply (wp_forward_nullary with "Hfn"); iApply ("Hapi" with "Hs").
  Qed.

  Lemma wp_collect client api :
    fntbl_entry client (impl_client_collect api) -∗ collect_api runtime run_cycle api -∗
    collect_api runtime run_cycle client.
  Proof.
    iIntros "#Hfn #Hapi !>" (s err) "Hs".
    iApply (wp_forward_nullary with "Hfn"). iApply ("Hapi" with "Hs").
  Qed.

  Lemma wp_observation field client api :
    fntbl_entry client (observe_client field api) -∗ observe_api runtime model receiver field api -∗
    observe_api runtime model receiver field client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p x s err) "Hp Hs".
    destruct field; iApply (wp_forward_ptr with "Hfn"); iApply ("Hapi" with "Hp Hs").
  Qed.

  Lemma wp_track on client api :
    fntbl_entry client (tracking_client on api) -∗ tracking_api runtime model relinkable on api -∗
    tracking_api runtime model relinkable on client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p x s err Hcan) "Hp Hs".
    destruct on; iApply (wp_forward_void [("receiver", PtrOp)] client api [val_of_loc p] with "Hfn");
      try check_forwarder; try check_arguments; iApply ("Hapi" with "[] Hp Hs"); done.
  Qed.

  Lemma wp_delete client api :
    fntbl_entry client (impl_client_gc_del api) -∗ delete_api runtime model drained api -∗
    delete_api runtime model drained client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p x s err Hready) "Hp Hs".
    iApply (wp_forward_void [("receiver", PtrOp)] client api [val_of_loc p] with "Hfn");
      [check_forwarder|check_arguments|]. iApply ("Hapi" with "[] Hp Hs"). done.
  Qed.

  (* The call under Disable cannot run a finalizer, even if the caller
     was already in a callback. Both branches restore the entire state. *)
  Theorem wp_paused_collect client gc disable enable query s err :
    fntbl_entry client (impl_client_paused_collect gc disable enable query) -∗
    collect_api runtime run_cycle gc -∗ control_api runtime Disable disable -∗
    control_api runtime Enable enable -∗ control_api runtime Query query -∗
    runtime s err -∗
    WP Call (Val client) [] {{ v,
      ⌜val_to_Z v i32 = Some (bool_code (enabled s))⌝ ∗ runtime s err }}.
  Proof.
    iIntros "Hfn Hgc Hdisable Henable Hquery Hs".
    iApply (wp_call (val_of_loc client) [] with "Hfn"); [apply val_to_of_loc|constructor|].
    iNext. iIntros (args locals _) "Hargs Hlocals".
    iDestruct (big_sepL2_nil_inv_r with "Hargs") as %->.
    iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
    iExists (λ v, (⌜val_to_Z v i32 = Some (bool_code (enabled s))⌝ ∗ runtime s err)%I).
    iSplitL "Hs Hgc Hdisable Henable Hquery"; last (iIntros (v) "Hv"; simpl; by iFrame).
    iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iPoseProof (wp_control with "Hdisable Hs") as "Hcontrol". iApply (wp_wand with "Hcontrol"). iIntros (v) "[%Hv Hs]".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv).
    destruct s as [[|] busy w]; simpl;
      iApply wps_goto; [rewrite lookup_fmap; reflexivity| |rewrite lookup_fmap; reflexivity|].
    all: iNext; simpl; wps_bind;
      iPoseProof (wp_collect_idle runtime run_cycle gc (GCState false busy w) err (or_introl eq_refl) with "Hgc Hs") as "Hcall";
      iApply (wp_wand with "Hcall"); iIntros (n) "[_ Hs]";
      iApply wps_exprs; iApply step_fupd_intro => //; iModIntro.
    { wps_bind. iPoseProof (wp_control with "Henable Hs") as "Hcontrol". iApply (wp_wand with "Hcontrol"). iIntros (old) "[_ Hs]".
      iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
      iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. simpl. wps_bind. iPoseProof (wp_control with "Hquery Hs") as "Hcontrol". iApply (wp_wand with "Hcontrol").
      iIntros (r) "H". iApply wps_return. done. }
    iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
    iNext. simpl. wps_bind. iPoseProof (wp_control with "Hquery Hs") as "Hcontrol". iApply (wp_wand with "Hcontrol").
    iIntros (r) "H". iApply wps_return. done.
  Qed.
End Clients.

(* The null path returns after the first collection. On the other path
   the local protects the exception across the context replacement. *)
Section Pending.
  Context `{!refinedcG Σ}.

  Definition pending_steps (put clear gc : loc) (Φ : val -> iProp Σ) :=
    on_pointer (Φ (i2v (-1) ssize_t))
      (λ p, WP Call (Val clear) [Val p; Val NULL_loc] {{ _,
        WP call_ptr put p {{ _, WP Call (Val gc) [] {{ Φ }} }} }})%I.

  Theorem wp_collect_clear_pending_body client take put clear gc Φ :
    fntbl_entry client (impl_client_collect_clear_pending take put clear gc) -∗
    WP Call (Val gc) [] {{ _, WP Call (Val take) [] {{ pending_steps put clear gc Φ }} }} -∗
    WP Call (Val client) [] {{ Φ }}.
  Proof.
    iIntros "Hfn Hrun".
    iApply (wp_call (val_of_loc client) [] with "Hfn"); [apply val_to_of_loc|constructor|].
    iNext. iIntros (args locals _) "Hargs Hlocals".
    iDestruct (big_sepL2_nil_inv_r with "Hargs") as %->.
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|c [|? ?]]; try discriminate.
    iDestruct "Hlocals" as "[Hc _]".
    iExists (λ r, (c ↦|void*| ∗ Φ r)%I).
    iSplitL "Hc Hrun"; last (iIntros (r) "[Hc Hv]"; simpl; by iFrame).
    iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply (wp_wand with "Hrun"). iIntros (n) "Htake".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    wps_bind. iApply (wp_wand with "Htake"). iIntros (v) "H".
    iApply (wps_pointer_branch with "Hc H"). iSplit.
    - iIntros "Hc Hnull".
      iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. simpl. wps_bind. iApply wp_operand.
      iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
      iApply (wp_cast_int _ _ (i2v (-1) ssize_t) (-1)); [done|done|]. iNext.
      iApply wps_return. by iFrame.
    - iIntros (p Hc) "Hc Hclear".
      iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. simpl. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local with "Hc"); first done. iIntros "Hc".
      iApply @wp_value. simpl.
      iApply (wp_wand with "Hclear"). iIntros (u) "Hput".
      iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
      wps_bind. iApply (wp_call_pointer with "Hc"); first done. iIntros "Hc".
      iDestruct (forget_pointer _ _ Hc with "Hc") as "Hc".
      iApply (wp_wand with "Hput"). iIntros (a) "Hcollect".
      iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
      wps_bind. iApply (wp_wand with "Hcollect"). iIntros (r) "Hr".
      iApply wps_return. by iFrame.
  Qed.
End Pending.
