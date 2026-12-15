From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Traceback FrameScopes.
From SnakeEyes.Iris Require Import Contract FrameScopes.
From SnakeEyes.CAPI Require Import Unary Reference Binding Traceback.

Section Scopes.
  Context `{!refinedcG Σ}.
  Context {W A O E : Type}.
  Variable m : scopes W A O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.
  Variable owned : loc -> O -> iProp Σ.

  Definition scope_entry (api : loc) :=
    projected_binding (λ _ : unit, Call (Val api) []) id.

  Definition namespace_api key mode api :=
    namespace_spec m runtime pointer_value live address owned key mode (scope_entry api).

  Definition frame_api api :=
    get_frame_spec m runtime pointer_value live address (scope_entry api).

  Definition locals_api mode api :=
    locals_spec m runtime pointer_value live address owned mode (scope_entry api).

  Lemma wp_retain key get promote w err :
    namespace_api key Borrow get -∗
    xnewref_spec runtime owned live address promote -∗ runtime w err -∗
    WP Call (Val get) [] {{ v, WP Call (Val promote) [Val v] {{ r,
       optional_ref owned (lookup m key w) r ∗ runtime w err }} }}.
  Proof.
    iIntros "#Hget #Hpromote Hw".
    iPoseProof ("Hget" with "Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[%Hv Hw]".
    iPoseProof ("Hpromote" $! v (lookup m key w) w err with "[] Hw") as "H".
    { iPureIntro. by apply borrowed_equiv. }
    iApply (wp_wand with "H"). iIntros (r) "[_ $]".
  Qed.

  Variable receiver : loc -> O -> iProp Σ.
  Variable loaned : W -> option E -> iProp Σ.

  Definition frame_access := frame_loan m runtime live address wp_if_precond receiver loaned.
  Definition code_post := code_result m runtime pointer_value owned.

  Definition inspected (read : loc) w v : iProp Σ :=
    (∃ p, ⌜val_to_loc v = Some p⌝ ∗ wp_if_precond p ∗
      ((⌜p = NULL_loc⌝ ∗ code_post w (val_of_loc NULL_loc)) ∨
       (⌜p.2 <> 0⌝ ∗ WP call_ptr read p {{ code_post w }})))%I.

  Lemma wp_frame_code get read w :
    frame_api get -∗ code_api (traces m) loaned receiver owned read -∗
    frame_access -∗ runtime w None -∗
    WP Call (Val get) [] {{ inspected read w }}.
  Proof.
    iIntros "Hget Hread Haccess Hw".
    iPoseProof (run_current_code m runtime pointer_value live address owned
      wp_if_precond receiver loaned (scope_entry get) (projected_binding (call_ptr read) id)
      w with "Hget Hread Haccess Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[[%Hv Hnull]|H]".
    - iExists NULL_loc. iSplit; first done. iSplitR; first iApply wp_if_precond_null.
      iLeft. iSplit; first done. iApply "Hnull". iPureIntro. apply val_to_of_loc.
    - iDestruct "H" as (p [Hv Hnz]) "[Htest H]".
      iExists p. iFrame "Htest". iSplit; first done. iRight. by iFrame.
  Qed.
End Scopes.
