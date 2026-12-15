From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Indexed ParseArgs PathConversion
  ParseUnits ParseConverters.
From SnakeEyes.Iris Require Import Contract ParseUnits ParseConverters.
From SnakeEyes.CAPI Require Import CString AsciiConversion PathConversion ParseUnits.

Definition destination (S : Type) := (loc * loc * S)%type.
Definition converter_args {S} (d : destination S) := [d.1.1;d.1.2].

Section Paths.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable args : parser W O E.
  Variable paths : path_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Local Notation input := (path_input receiver).
  Local Notation at_slot := (path_slot paths runtime input NULL_loc saved
    (strong owned) cleared converter_binding).

  Definition parse_paths n api :=
    tuple_api (path_units args paths) runtime input at_slot converter_args n api.

  Definition two fmt := matches_body [79;38;79;38] fmt.

  Lemma wp_paths api h f d1 d2 t x y k l fmt w :
    contents (arrays args) TuplePayload w t = Some [x;y] -> two fmt ->
    parse_paths 2 api -∗ input h t -∗ name f fmt -∗
    at_slot k d1 Unchanged -∗ at_slot l d2 Unchanged -∗ runtime w None -∗
    WP unit_call converter_args api (h,f,[d1;d2]) {{ v, ∃ r,
      ⌜val_to_Z v i32 = Some (encode_result (λ _, 1) 0 (outcome r)).1⌝ ∗
      input h t ∗ name f fmt ∗ ∃ after, ⌜pair_cases paths k l x y w r after⌝ ∗
        slots at_slot [k;l] [d1;d2] (outputs r) ∗ runtime after (Effects.pending (outcome r)) }}.
  Proof.
    iIntros (Ht Hfmt) "Hapi Hh Hf Hd1 Hd2 Hw".
    iPoseProof (run_pair args paths runtime input NULL_loc saved (strong owned) cleared
      converter_binding name (unit_entry converter_args api) h f d1 d2 t x y k l fmt w Ht Hfmt
      with "Hapi Hh Hf Hd1 Hd2 Hw") as "H". iExact "H".
  Qed.

  Lemma wp_later_failure api h f a p old b q prev t x y k l bytes fmt w (cause : E -> W -> Prop) :
    contents (arrays args) TuplePayload w t = Some [x;y] -> two fmt ->
    view paths w x = Some (k,bytes) -> ~ List.In 0 bytes ->
    (forall out mid, convert paths l y w out mid -> ∃ e, out = Raised e ∧ cause e mid) ->
    parse_paths 2 api -∗ input h t -∗ name f fmt -∗
    converter_api paths runtime receiver owned k a -∗ saved p old -∗
    converter_api paths runtime receiver owned l b -∗ saved q prev -∗ runtime w None -∗
    WP unit_call converter_args api (h,f,[(a,p,old);(b,q,prev)]) {{ v,
      ⌜val_to_Z v i32 = Some 0⌝ ∗ input h t ∗ name f fmt ∗ cleared p ∗ saved q prev ∗
      ∃ e failed after, ⌜cause e failed ∧ release paths x (Some e) failed after⌝ ∗
        runtime after (Some e) }}.
  Proof.
    iIntros (Ht Hfmt Hx Hbytes Hy) "Hapi Hh Hf Ha Hp Hb Hq Hw".
    iPoseProof (wp_paths api h f (a,p,old) (b,q,prev) t x y k l fmt w Ht Hfmt
      with "Hapi Hh Hf [Ha Hp] [Hb Hq] Hw") as "H"; [iFrame|iFrame|].
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (r Hv) "($ & $ & H)". iDestruct "H" as (after Hcase) "[Hd Hw]".
    destruct (later_failure paths _ _ _ _ _ _ cause _ _ Hx Hbytes Hy Hcase)
      as (e & failed & -> & Hcause & Hdrop).
    iDestruct "Hd" as "[[_ Hp] [[_ Hq] _]]". iFrame "Hp Hq". iSplit; first done.
    iExists e, failed, after. by iFrame.
  Qed.

  Lemma wp_pair_values api h f a p old b q prev t x y k l bytes more fmt w :
    contents (arrays args) TuplePayload w t = Some [x;y] -> two fmt ->
    view paths w x = Some (k,bytes) -> ~ List.In 0 bytes ->
    view paths w y = Some (l,more) -> ~ List.In 0 more ->
    parse_paths 2 api -∗ input h t -∗ name f fmt -∗
    converter_api paths runtime receiver owned k a -∗ saved p old -∗
    converter_api paths runtime receiver owned l b -∗ saved q prev -∗ runtime w None -∗
    WP unit_call converter_args api (h,f,[(a,p,old);(b,q,prev)]) {{ v,
      ⌜val_to_Z v i32 = Some 1⌝ ∗ input h t ∗ name f fmt ∗
      strong owned p x ∗ strong owned q y ∗ runtime w None }}.
  Proof.
    iIntros (Ht Hfmt Hx Hbytes Hy Hmore) "Hapi Hh Hf Ha Hp Hb Hq Hw".
    iPoseProof (wp_paths api h f (a,p,old) (b,q,prev) t x y k l fmt w Ht Hfmt
      with "Hapi Hh Hf [Ha Hp] [Hb Hq] Hw") as "H"; [iFrame|iFrame|].
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (r Hv) "($ & $ & H)". iDestruct "H" as (after Hcase) "[Hd Hw]".
    destruct (both_values paths _ _ _ _ _ _ _ _ _ Hx Hbytes Hy Hmore Hcase) as [-> ->].
    iDestruct "Hd" as "[[_ Hp] [[_ Hq] _]]". by iFrame.
  Qed.
End Paths.
