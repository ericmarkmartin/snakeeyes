From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Text.
From SnakeEyes.CAPI Require Import Indexed Text.
From SnakeEyes.CPython Require Import UnicodeReadFrame UnicodeReadBounds
  UnicodeReadHit UnicodeReadAccess.

Local Open Scope Z_scope.

Section Read.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : text_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Definition char_loans e links :=
    (□ ∀ p x s w i, ⌜string_view model w x s⌝ -∗ receiver p x -∗ runtime w None -∗
      char_access e links p s i (receiver p x ∗ runtime w None))%I.

  Definition char_rows e links :=
    (□ ∀ p x s w, ⌜string_view model w x s⌝ -∗ receiver p x -∗ runtime w None -∗
      ∃ path width, char_entries e links path ∗ char_row p path width s ∗
        (char_row p path width s -∗ receiver p x ∗ runtime w None))%I.

  Lemma char_row_loans e links :
    char_rows e links -∗ char_loans e links.
  Proof.
    iIntros "#Hrows !>" (p x s w i Hview) "Hp Hw".
    iDestruct ("Hrows" $! p x s w with "[] Hp Hw") as (path width)
      "(Hentries & Hrow & Hclose)"; first done.
    iDestruct (char_row_access _ _ _ _ _ _ i with "Hentries Hrow") as "[$ Haccess]".
    destruct (at_index s i).
    - iDestruct "Haccess" as (path' width') "(Hentries & Hloc & Hunit & Hrestore)".
      iExists path', width'. iFrame "Hentries Hloc Hunit". iIntros "Hshape Hloc Hunit".
      by iApply ("Hclose" with "(Hrestore Hshape Hloc Hunit)").
    - iIntros "Hshape". by iApply ("Hclose" with "(Haccess Hshape)").
  Qed.

  Definition char_errors e :=
    (□ ∀ w, runtime w None -∗ WP char_read_error e {{ _,
      ∃ err after, ⌜fail_text model StringIndex w err after⌝ ∗ runtime after (Some err) }})%I.

  (* The exception service is invoked only on a miss, after returning
     the loan. A raised exception can therefore change the world. *)
  Theorem wp_read_char_api e links api :
    fntbl_entry api (char_read_body e) -∗ char_checks e -∗
    char_loans e links -∗ char_errors e -∗ read_spec model runtime receiver api.
  Proof.
    iIntros "#Hfn #Hchecks #Hloans #Herror !>" (p iv x s i w Hi) "[Hp %Hs] Hw".
    iPoseProof ("Hloans" $! p x s w i with "[] Hp Hw") as "Hloan"; first done.
    iApply (wp_PyUnicode_ReadChar _ _ _ _ _ _ _ _ _ Hi with "Hfn Hchecks Hloan").
    rewrite /char_result. destruct (at_index s i) as [c|] eqn:Hread.
    - iIntros (v Hv) "[Hp Hw]". iExists (Returned c). iSplit; first done.
      iExists w. iFrame. iPureIntro. by rewrite /read_char Hread.
    - iIntros "[Hp Hw]". iApply (wp_wand with "(Herror Hw)"). iIntros (v) "Hout".
      iDestruct "Hout" as (err after Hfail) "Hw".
      iExists (Raised err). iSplit; first by iPureIntro; exact (proj2 read_sentinel_value).
      iExists after. iFrame. iPureIntro. rewrite /read_char Hread. by exists err.
  Qed.
End Read.
