From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import Fields Thread GCTrackCode.

Local Open Scope string_scope.

Lemma gc_thread_body tls :
  impl__PyThreadState_GET tls = ExceptionCode.impl__PyThreadState_GET tls.
Proof. done. Qed.

Lemma gc_interpreter_layout :
  ly_size struct__ts = 312%nat /\
  offset_of (sl_members struct__ts) "interp" = Some 16%nat /\
  Z.of_nat (ly_size struct__is) = 194984%Z /\
  (Z.of_nat <$> offset_of (sl_members struct__is) "gc") = Some 7400%Z /\
  ly_size struct__gc_runtime_state = 240%nat /\
  offset_of (sl_members struct__gc_runtime_state) "generation0" = Some 96%nat.
Proof. vm_compute. done. Qed.

Definition interpreter_gc interp := interp at{struct__is}ₗ "gc".

Section Interpreter.
  Context `{!refinedcG Σ}.

  Definition interpreter_field t interp := ptr_field t struct__ts "interp" interp.
  Definition generation_field interp head : iProp Σ :=
    (loc_in_bounds interp (ly_size struct__is) ∗
     ptr_field (interpreter_gc interp) struct__gc_runtime_state "generation0" head)%I.

  Lemma gc_thread_get f tls t :
    fntbl_entry f (impl__PyThreadState_GET tls) -∗
    thread_get (λ _ : unit, λ _ : option unit, thread_cell tls t) f t.
  Proof.
    iIntros "#Hfn". rewrite gc_thread_body.
    iApply (wp__PyThreadState_GET _ _ tls with "Hfn").
    iIntros "!>" (w err) "Hcell". iFrame. by iIntros "$".
  Qed.

  Lemma wp__PyInterpreterState_GET api f tls t interp :
    fntbl_entry api (impl__PyInterpreterState_GET f) -∗
    fntbl_entry f (impl__PyThreadState_GET tls) -∗
    thread_cell tls t -∗ interpreter_field t interp -∗
    WP Call (Val api) [] {{ r,
      ⌜r = val_of_loc interp⌝ ∗ thread_cell tls t ∗ interpreter_field t interp }}.
  Proof.
    iIntros "Hapi Hget Hcell Hfield".
    iPoseProof (gc_thread_get _ _ t with "Hget") as "#Hthread".
    iApply (wp_thread_frame with "Hapi"); [done|done|done|].
    iIntros (a) "Ha". iApply wps_goto; first by rewrite /thread_blocks lookup_fmap /=.
    iNext. rewrite /subst_stmt /subst_l /subst /=.
    iApply (wps_get_thread _ _ _ tt None with "Hthread Hcell Ha").
    iIntros (Ha) "Ha Hcell". wps_bind.
    iPoseProof (read_local _ t Ha) as "#Hlocal".
    iPoseProof (read_field _ _ _ struct__ts "interp" interp ltac:(by eexists)
      with "Hlocal") as "#Hread".
    iApply ("Hread" with "[$Ha $Hfield]"). iIntros "[Ha Hfield]". iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha". by iFrame.
  Qed.

  Lemma read_gc_address a interp :
    has_layout_loc a void* -> loc_in_bounds interp (ly_size struct__is) -∗
    reads_ptr (a ↦ val_of_loc interp) ((use{PtrOp} (Val a)) at{struct__is} "gc")%E
      (interpreter_gc interp).
  Proof.
    intros Ha. iIntros "#Hb !>" (Φ) "Ha HΦ".
    iPoseProof (read_local _ interp Ha) as "#Hlocal". wp_bind.
    iApply ("Hlocal" with "Ha"). iIntros "Ha".
    iApply (wp_get_member _ _ _ struct__is "gc" with "Hb");
      [apply val_to_of_loc|by eexists|]. iNext. by iApply "HΦ".
  Qed.

  Lemma read_generation a interp head :
    has_layout_loc a void* ->
    ⊢ reads_ptr (a ↦ val_of_loc interp ∗ generation_field interp head)
       (use{PtrOp} (((use{PtrOp} (Val a)) at{struct__is} "gc")
          at{struct__gc_runtime_state} "generation0"))%E head.
  Proof.
    intros Ha. iIntros "!>" (Φ) "(Ha & #Hb & Hfield) HΦ".
    iPoseProof (read_gc_address _ _ Ha with "Hb") as "#Hgc".
    iPoseProof (read_field _ _ _ struct__gc_runtime_state "generation0" head
      ltac:(by eexists) with "Hgc") as "#Hread".
    iApply ("Hread" with "[$Ha $Hfield]"). iIntros "[Ha Hfield]".
    by iApply ("HΦ" with "[$Ha $Hb $Hfield]").
  Qed.
End Interpreter.
