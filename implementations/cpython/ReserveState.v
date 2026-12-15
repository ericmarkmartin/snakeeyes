From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import Fields Thread GCTrackCode GCInterpreter GCTrackFrame
  MemoryErrorCode ReserveFields NoMemoryGuard NoMemory.

Local Open Scope string_scope.

Record reserve_env := ReserveEnv {
  reserve_runtime : loc;
  reserve_base_new : loc;
  reserve_track : loc;
  reserve_retain : loc;
  reserve_initialize : loc;
  reserve_state : loc;
}.

Definition reserve_body e c d :=
  impl_get_memory_error (memory_class e) (reserve_runtime d) (reserve_base_new d)
    (get_interpreter c) (reserve_track d) (reserve_retain d) (reserve_initialize d)
    (reserve_state d).

Section State.
  Context `{!refinedcG Σ}.

  Definition reserve_entries e c d : iProp Σ :=
    (fntbl_entry (memory_get e) (reserve_body e c d) ∗
     fntbl_entry (reserve_state d) (impl_get_exc_state (get_interpreter c)) ∗
     fntbl_entry (get_interpreter c) (impl__PyInterpreterState_GET (get_thread c)) ∗
     fntbl_entry (get_thread c) (impl__PyThreadState_GET (thread_tls c)))%I.

  Definition reserve_thread c t interp : iProp Σ :=
    (loc_in_bounds interp (ly_size struct__is) ∗ thread_cell (thread_tls c) t ∗
     interpreter_field t interp)%I.

  Lemma wp_get_exc_state e c d t interp :
    reserve_entries e c d -∗ reserve_thread c t interp -∗
    WP Call (Val (reserve_state d)) [] {{ v, ⌜v = val_of_loc (exception_state interp)⌝ ∗
      reserve_thread c t interp }}.
  Proof.
    iIntros "(_ & Hfn & Hget & Htls) Hctx".
    iApply (wp_call (val_of_loc (reserve_state d)) [] with "Hfn"); first apply val_to_of_loc.
    - constructor.
    - iNext. iIntros (args locals _) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hargs") as %->.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|a [|? ?]]; try discriminate. simpl.
      iDestruct "Hlocals" as "[Ha _]".
      iExists (λ v, (a ↦|void*| ∗ ⌜v = val_of_loc (exception_state interp)⌝ ∗
        reserve_thread c t interp)%I).
      iSplitL; last by iIntros (v) "[Ha Hpost]"; iFrame.
      iApply wps_goto; [by rewrite lookup_fmap /=|iNext].
      remember struct__is as sl. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iDestruct "Hctx" as "(#Hb & Hthread & Hfield)".
      iPoseProof (wp__PyInterpreterState_GET with "Hget Htls Hthread Hfield") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (r) "(-> & Hthread & Hfield)".
      iApply (wps_store _ _ _ PtrOp with "Ha"); first apply val_of_loc_n_length.
      iIntros (Ha) "Ha". wps_bind. subst sl.
      iPoseProof (read_local _ interp Ha) as "#Hlocal".
      iPoseProof (read_embedded _ _ _ struct__is "exc_state" ltac:(by eexists)
        with "Hb Hlocal") as "#Hstate".
      iApply ("Hstate" with "Ha"). iIntros "Ha". iApply wps_return.
      iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
      iSplit; first done. by iFrame "Hb ∗".
  Qed.
End State.
