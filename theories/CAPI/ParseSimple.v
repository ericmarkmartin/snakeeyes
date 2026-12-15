From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Indexed ParseArgs ParseUnits ParseSimple.
From SnakeEyes.Iris Require Import Contract ParseUnits ParseSimple.
From SnakeEyes.CAPI Require Import AsciiConversion ParseUnits ParseProfile.

Section Simple.
  Context `{!refinedcG Σ} {W O A Y E D : Type}.
  Variable args : parser W O E.
  Variable spell : A -> text.
  Variable step : A -> O -> effect W Y E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable slot : A -> D -> cell_state Y -> iProp Σ.
  Variable spread : D -> list loc.
  Variable shape : list D -> Prop.
  Local Notation model := (simple args spell step).
  Local Notation parse := (profile_api spread shape model runtime receiver slot).

  Lemma wp_one api h f d t a x bytes w :
    contents (arrays args) TuplePayload w t = Some [x] ->
    matches_body (spell a) bytes -> shape [d] ->
    parse 1 api -∗ receiver h t -∗ name f bytes -∗ slot a d Unchanged -∗ runtime w None -∗
    WP unit_call spread api (h,f,[d]) {{ v,
      receiver h t ∗ name f bytes ∗ ∃ out after,
      ⌜val_to_Z v i32 = Some (encode_result (λ _, 1) 0 out).1 ∧ step a x w out after⌝ ∗
      slot a d (Iris.ParseSimple.written out) ∗ runtime after (pending out) }}.
  Proof.
    iIntros (Hx Hfmt Hshape) "Hapi Hh Hf Hd Hw".
    iPoseProof (run_one args spell step runtime receiver slot name (profile_entry spread shape api)
      h f d t a x bytes w Hx Hfmt with "Hapi Hh Hf Hd Hw") as "H".
    iApply (wp_wand with "(H [//])"). iIntros (v) "H".
    iDestruct "H" as (r Hv) "($ & $ & H)". iDestruct "H" as (out after [-> Hout]) "[Hd Hw]".
    iExists out, after. iFrame. by destruct out.
  Qed.

  Lemma wp_pair api h f d1 d2 t a b x y bytes w :
    contents (arrays args) TuplePayload w t = Some [x;y] ->
    matches_body (spell a ++ spell b) bytes -> shape [d1;d2] ->
    parse 2 api -∗ receiver h t -∗ name f bytes -∗
    slot a d1 Unchanged -∗ slot b d2 Unchanged -∗ runtime w None -∗
    WP unit_call spread api (h,f,[d1;d2]) {{ v,
      receiver h t ∗ name f bytes ∗ ∃ r after,
      ⌜val_to_Z v i32 = Some (encode_result (λ _, 1) 0 (outcome r)).1 ∧
        collect step [a;b] [x;y] w r after⌝ ∗
      slots slot [a;b] [d1;d2] (outputs r) ∗ runtime after (pending (outcome r)) }}.
  Proof.
    iIntros (Ht Hfmt Hshape) "#Hapi Hh Hf Hd1 Hd2 Hw".
    iPoseProof ("Hapi" $! h f [d1;d2] t [a;b] 2%nat bytes w
      with "[] Hh Hf [Hd1 Hd2] Hw") as "H".
    { iPureIntro. rewrite /profile /valid /body /= !app_nil_r.
      repeat split; try done. change (2 <= 8)%nat. lia. }
    { rewrite /fresh /=. by iFrame. }
    iApply (wp_wand with "(H [//])"). iIntros (v) "H".
    iDestruct "H" as (r Hv) "($ & $ & H)".
    iDestruct "H" as (after Hparse) "[Hd Hw]".
    iExists r, after. iFrame. iPureIntro. split; first done.
    by apply (tuple_exact args spell step [a;b] [x;y] t w r after Ht eq_refl).
  Qed.
End Simple.
