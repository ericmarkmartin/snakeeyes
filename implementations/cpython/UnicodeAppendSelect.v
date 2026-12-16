From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary.
From SnakeEyes.CPython Require Import ReserveCells UnicodeJoinFrame UnicodeJoinEmpty
  UnicodeAppendFrame UnicodeAppendArguments UnicodeAppendStore.

Local Open Scope string_scope.

Section Shortcuts.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ) (K : loc -> iProp Σ).

  Definition ua_select e pv p q K Φ :=
    uj_pick (ua_common e) p q (ua_take e pv p q (Φ VOID)) (Φ VOID) (K p).

  (* Both operands have passed their type checks. Test the left one
     first. A right empty shortcut keeps the old slot untouched. *)
  Lemma wp_ua_shortcuts api e pv q K Φ :
    fntbl_entry api (ua_body e) -∗
    ua_args e pv q (λ p, ua_select e pv p q K Φ) Φ -∗
    (∀ s p, ua_side s pv -∗ uj_args (ua_shared s) p q -∗ uj_temps (ua_shared s) -∗ K p -∗
      WPs Goto "#4" {{ ua_blocks e s, ua_post s Φ }}) -∗
    WP call_pair api pv q {{ Φ }}.
  Proof.
    iIntros "Hapi Hargs Hnext".
    iApply (wp_ua_arguments with "Hapi Hargs"). iIntros (s p) "Hside Hargs Htemps Hpick".
    uj_jump. iApply (wps_uj_first with "Hargs Htemps Hpick"). iSplit.
    - iIntros "Hargs Htemps Htake". by iApply (wps_ua_take with "Hside Hargs Htemps Htake").
    - iIntros (z) "Hargs Htemps Hmore". uj_jump. uj_jump.
      iApply (wps_uj_second with "Hargs Htemps Hmore"). iSplit.
      + iIntros "Hargs Htemps Hdone". iDestruct "Hside" as "[Ha Ht]".
        iDestruct (forget_word with "Ha") as "Ha".
        iDestruct (uj_close with "Hargs Htemps") as "Hlocals".
        uj_jump. iApply wps_return. by iFrame.
      + iIntros "Hargs Htemps Hboth". uj_jump.
        by iApply ("Hnext" with "Hside Hargs Htemps Hboth").
  Qed.
End Shortcuts.
