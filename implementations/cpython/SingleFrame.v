From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import IndexedFrame.

Local Open Scope string_scope.

(* One pointer argument and the generated local-variable layout. *)
Definition single_blocks fn arg (a : loc) (locals : list loc) :=
  subst_stmt ((arg, val_of_loc a) :: zip (f_local_vars fn).*1 (val_of_loc <$> locals))
    <$> f_code fn.

Ltac single_jump :=
  iApply wps_goto; [rewrite /single_blocks lookup_fmap; done|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition single_post fn a locals (Φ : val -> iProp Σ) v :=
    (a ↦|void*| ∗ indexed_locals fn locals ∗ Φ v)%I.

  Lemma wp_single_frame fn arg api p Φ :
    f_args fn = [(arg, void*)] -> f_init fn = "#0" ->
    fntbl_entry api fn -∗
    (∀ a locals, ⌜has_layout_loc a void*⌝ -∗
      a ↦ val_of_loc p -∗ indexed_locals fn locals -∗
      WPs Goto "#0" {{ single_blocks fn arg a locals, single_post fn a locals Φ }}) -∗
    WP call_ptr api p {{ Φ }}.
  Proof.
    iIntros (Hargs Hinit) "Hapi Hbody".
    iApply (wp_call (val_of_loc api) [val_of_loc p] with "Hapi").
    - apply val_to_of_loc.
    - rewrite Hargs. constructor; [apply val_of_loc_n_length|constructor].
    - rewrite Hargs Hinit. iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst. inversion Htail; subst.
      iDestruct "Hargs" as "[Ha _]".
      iExists (single_post fn a locals Φ). iSplitL.
      + by iApply ("Hbody" with "[] Ha Hlocals").
      + iIntros (v) "(Ha & Hlocals & HΦ)". simpl. by iFrame.
  Qed.
End Frame.
