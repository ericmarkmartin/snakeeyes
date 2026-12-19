From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Exception CheckedPointer.

(* A client can take, test and use its pending exception as a receiver.
   It keeps that strong reference across the call. Only the callee's
   empty outgoing indicator justifies the simple restore rule. *)
Section Pending.
  Context `{!refinedcG Σ} {W E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> E -> iProp Σ.

  Definition install_first (put : loc) : iProp Σ :=
    (□ ∀ w err v, exception_reference owned err v -∗ runtime w None -∗
      WP Call (Val put) [Val v] {{ _, runtime w err }})%I.

  Lemma install_from_full release put :
    set_raised_spec runtime owned release put -∗ install_first put.
  Proof.
    iIntros "#Hput !>" (w err v) "Href Hs".
    iApply (wp_wand with "(Hput Href Hs)"). iIntros (_) "H".
    by iDestruct "H" as (after ->) "$".
  Qed.

  (* Permission to test a live pointer can depend on its storage in the
     current world. There is no demand for a globally valid address. *)
  Definition while_clear (act : loc -> expr) x w after : iProp Σ :=
    (∀ p, owned p x -∗ runtime w None -∗ wp_if_precond p ∗
      WP act p {{ _, owned p x ∗ runtime after None }})%I.

  Lemma wp_use_pending take put act x w after (absent resume : iProp Σ) :
    get_raised_spec runtime owned take -∗ install_first put -∗
    while_clear act x w after -∗ runtime w (Some x) -∗
    (runtime after (Some x) -∗ resume) -∗
    WP Call (Val take) [] {{ v, on_pointer absent
      (λ p, WP act p {{ _, WP call_ptr put p {{ _, resume }} }}) v }}.
  Proof.
    iIntros "#Hget #Hput Hact Hs Hresume".
    iApply (wp_wand with "(Hget Hs)"). iIntros (v) "[Href Hs]".
    iDestruct "Href" as (p [Hv Hnz]) "Hp".
    iDestruct ("Hact" with "Hp Hs") as "[Htest Hcall]".
    iRight. iExists p. iSplit; first done. iFrame "Htest".
    iApply (wp_wand with "Hcall"). iIntros (_) "[Hp Hs]".
    iPoseProof ("Hput" $! after (Some x) (val_of_loc p) with "[Hp] Hs") as "H".
    { iExists p. iFrame. by iPureIntro; split; first apply val_to_of_loc. }
    iApply (wp_wand with "H"). by iIntros (_) "Hs"; iApply "Hresume".
  Qed.

  Lemma wp_no_pending take w (absent : iProp Σ) (present : loc -> iProp Σ) :
    get_raised_spec runtime owned take -∗ runtime w None -∗
    (runtime w None -∗ absent) -∗
    WP Call (Val take) [] {{ on_pointer absent present }}.
  Proof.
    iIntros "#Hget Hs Hk".
    iApply (wp_wand with "(Hget Hs)"). iIntros (v) "[%Hv Hs]".
    iLeft. iSplit; first done. by iApply "Hk".
  Qed.
End Pending.
