From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Methods.
From SnakeEyes.CAPI Require Import Unary Stack PointerArray Reference.
From SnakeEyes.CPython Require Import ReferenceWrappers ReferenceTemps MethodDispatch.

Section Cleanup.
  Context {W S E : Type} `{Countable Id, !refinedcG Σ}.
  Variable methods : method_model W Id S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> Id -> iProp Σ.
  Variable target_owned : loc -> method_target Id -> iProp Σ.

  (* CPython saves a callback return value across Py_DECREF of the
     temporary callable. Deallocation may update the runtime state but
     must preserve the pending exception on the failure path. *)
  Lemma wps_method_cleanup blocks dec fn_local saved fn target (action : effect W Id E) w v Φ :
    has_layout_loc fn_local void* ->
    drop_target_spec methods runtime target_owned dec -∗
    fn_local ↦ val_of_loc fn -∗ saved ↦|void*| -∗ target_owned fn target -∗
    object_post runtime owned (action w) v -∗
    (fn_local ↦|void*| -∗ saved ↦|void*| -∗
      object_post runtime owned (cleanup (drop_target methods) target
        action w) v -∗ Φ v) -∗
    WPs (Val saved <-{PtrOp} Val v;
      expr: release_local dec fn_local;
      Return (use{PtrOp} (Val saved))) {{ blocks, Φ }}.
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
End Cleanup.
