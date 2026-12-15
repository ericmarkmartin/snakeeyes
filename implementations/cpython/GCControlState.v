From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Status.
From SnakeEyes.CPython Require Import Fields Thread GCInterpreter GCLinkFields GCLinkControls
  ReserveFields GCControlCode.

Local Open Scope string_scope.

Record control_env := ControlEnv {
  gc_tls : loc;
  current_thread : loc;
  current_interpreter : loc;
  get_state : loc;
}.

Lemma control_layout :
  struct__ts = GCAllocCode.struct__ts /\ struct__is = GCAllocCode.struct__is /\
  struct__gc_runtime_state = GCAllocCode.struct__gc_runtime_state.
Proof. repeat split; apply struct_layout_eq; done. Qed.

Lemma control_helpers get tls :
  impl__PyThreadState_GET tls = GCTrackCode.impl__PyThreadState_GET tls /\
  impl__PyInterpreterState_GET get = GCTrackCode.impl__PyInterpreterState_GET get.
Proof. done. Qed.

Section State.
  Context `{!refinedcG Σ}.

  Definition state_entries e : iProp Σ :=
    (fntbl_entry (get_state e) (impl_get_gc_state (current_interpreter e)) ∗
      fntbl_entry (current_interpreter e) (impl__PyInterpreterState_GET (current_thread e)) ∗
      fntbl_entry (current_thread e) (impl__PyThreadState_GET (gc_tls e)))%I.

  Definition gc_context e t interp : iProp Σ :=
    (loc_in_bounds interp (ly_size struct__is) ∗
     thread_cell (gc_tls e) t ∗ interpreter_field t interp)%I.

  Definition switch_cell interp old := signed_cell (enabled_field (interpreter_gc interp)) (bool_code old).

  Lemma control_bounds interp :
    loc_in_bounds interp (ly_size struct__is) -∗
    loc_in_bounds (interpreter_gc interp) (ly_size struct__gc_runtime_state).
  Proof.
    iIntros "#Hb".
    iApply (embedded_bounds struct__is struct__gc_runtime_state "gc" interp with "Hb").
    vm_compute. done.
  Qed.

  Lemma wp_gc_local fn api name (Φ : val -> iProp Σ) :
    f_args fn = [] -> f_local_vars fn = [(name, void*)] -> f_init fn = "#0" ->
    fntbl_entry api fn -∗
    (∀ a, a ↦|void*| -∗
      WPs Goto "#0" {{ pointer_blocks fn name a, λ r, a ↦|void*| ∗ Φ r }}) -∗
    WP Call (Val api) [] {{ Φ }}.
  Proof.
    iIntros (Hargs Hlocals Hinit) "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [] with "Hfn"); first apply val_to_of_loc.
    - rewrite Hargs. constructor.
    - rewrite Hargs Hlocals Hinit. iNext. iIntros (args locals _) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hargs") as %->.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|a [|? ?]]; try discriminate. simpl.
      iDestruct "Hlocals" as "[Ha _]". iExists (λ r, (a ↦|void*| ∗ Φ r)%I).
      iSplitL; first by iApply "Hbody". iIntros (r) "[Ha Hr]". by iFrame.
  Qed.

  Lemma wp_get_gc_state e t interp :
    state_entries e -∗ gc_context e t interp -∗
    WP Call (Val (get_state e)) [] {{ v,
      ⌜v = val_of_loc (interpreter_gc interp)⌝ ∗ gc_context e t interp }}.
  Proof.
    iIntros "(Hfn & Hinterp & Hget) (#Hb & Htls & Hfield)".
    iApply (wp_gc_local _ _ "interp" with "Hfn"); [done|done|done|].
    iIntros (a) "Ha". iApply wps_goto; [by rewrite /pointer_blocks lookup_fmap /=|iNext].
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iPoseProof (wp__PyInterpreterState_GET with "Hinterp Hget Htls Hfield") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "(-> & Htls & Hfield)".
    iApply (wps_store _ _ _ PtrOp with "Ha"); first apply val_of_loc_n_length.
    iIntros (Ha) "Ha". wps_bind.
    iPoseProof (read_gc_address _ _ Ha with "Hb") as "#Hread".
    iApply ("Hread" with "Ha"). iIntros "Ha". iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha". by iFrame "Ha Hb ∗".
  Qed.

  Lemma wps_prepare_state e t interp a s blocks Φ :
    state_entries e -∗ gc_context e t interp -∗ a ↦|void*| -∗
    (⌜has_layout_loc a void*⌝ -∗ a ↦ val_of_loc (interpreter_gc interp) -∗
      reads_ptr (a ↦ val_of_loc (interpreter_gc interp)) (enabled_expr a)
        (enabled_field (interpreter_gc interp)) -∗
      gc_context e t interp -∗ WPs s {{ blocks, Φ }}) -∗
    WPs (Val a <-{PtrOp} Call (Val (get_state e)) []; s) {{ blocks, Φ }}.
  Proof.
    iIntros "Hstate Hcontext Ha Hnext". wps_bind.
    iPoseProof (wp_get_gc_state with "Hstate Hcontext") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "[-> Hcontext]".
    iApply (wps_store _ _ _ PtrOp with "Ha"); first apply val_of_loc_n_length.
    iIntros (Ha) "Ha". iAssert (loc_in_bounds interp (ly_size struct__is)) as "#Hb".
    { by iDestruct "Hcontext" as "[$ _]". }
    iPoseProof (control_bounds with "Hb") as "#Hgc".
    iPoseProof (read_enabled a _ Ha with "Hgc") as "#Hread".
    by iApply ("Hnext" with "[] Ha Hread Hcontext").
  Qed.
End State.
