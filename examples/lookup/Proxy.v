From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Dictionary Lookup
  FilteredLookup ProxyLookup RequiredItem.
From SnakeEyes.CAPI Require Import Binary Status Reference Lookup.
From SnakeEyes.Examples.Lookup Require Import Code Proof Filtered.

Section Transfer.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : lookup_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable unicode : W -> O -> Prop.
  Variable client api p q : loc.
  Variable x k : O.
  Variable w : W.

  Lemma wp_item_at out after :
    effect_at (get model Item x k) w out after ->
    fntbl_entry client (impl_client_item api) -∗
    get_spec model runtime receiver owned unicode Item api -∗
    receiver p x -∗ receiver q k -∗ runtime w None -∗
    WP call_pair client p q {{ v, receiver p x ∗ receiver q k ∗
      new_ref_result runtime owned out after v }}.
  Proof.
    iIntros (Hout) "Hfn Hapi Hp Hq Hw".
    iPoseProof (wp_get_client model runtime receiver owned unicode Item client api
      p q x k w I with "Hfn Hapi Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (actual last Hstep) "H".
    destruct (proj1 (Hout actual last) Hstep) as [-> ->]. iExact "H".
  Qed.

  Lemma wp_optional_item_at out after :
    effect_at (optional_lookup model Item x k) w out after ->
    fntbl_entry client (impl_client_optional_item api) -∗
    optional_spec model runtime receiver owned unicode Item api -∗
    receiver p x -∗ receiver q k -∗ runtime w None -∗
    WP call_pair client p q {{ v, receiver p x ∗ receiver q k ∗
      let '(item, err) := encode_result id None out in
      optional_ref owned item v ∗ runtime after err }}.
  Proof.
    iIntros (Hout) "Hfn Hapi Hp Hq Hw".
    iPoseProof (wp_optional_client model runtime receiver owned unicode Item client api
      p q x k w I with "Hfn Hapi Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (actual last) "($ & $ & %Hstep & H)".
    destruct (proj1 (Hout actual last) Hstep) as [-> ->]. iExact "H".
  Qed.
End Transfer.

Section Proxy.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable tables : dict_model W O E.
  Variable miss : O -> O -> W -> E -> W -> Prop.
  Variable exact : W -> O -> bool.
  Variable other : lookup_model W O E.
  Variable target : W -> O -> option O.
  Local Notation inner := (items tables miss exact other).
  Local Notation model := (forwarded target inner).
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable unicode : W -> O -> Prop.
  Variable client api p q : loc.
  Variable x y k : O.
  Variable w : W.

  Lemma wp_proxy_required out after :
    target w x = Some y -> exact w y = true ->
    effect_at (required tables miss y k) w out after ->
    fntbl_entry client (impl_client_item api) -∗
    get_spec model runtime receiver owned unicode Item api -∗
    receiver p x -∗ receiver q k -∗ runtime w None -∗
    WP call_pair client p q {{ v, receiver p x ∗ receiver q k ∗
      new_ref_result runtime owned out after v }}.
  Proof.
    intros Htarget Hexact Hout. apply (wp_item_at model runtime receiver owned unicode
      client api p q x k w). apply (forward_at _ _ _ _ y _ _ _ Htarget).
    intros actual last. by rewrite (exact_get _ _ _ _ _ _ _ Hexact).
  Qed.

  (* Both optional reads expose NULL, but only the proxy has run
     cleanup and returned with a clear error indicator. *)
  Lemma wp_callback_optional (proxy : bool) e mid final :
    target w x = Some y -> target w y = None -> exact w y = true ->
    effect_at (lookup_value tables y k) w (Raised e) mid ->
    is_missing other Item e = true ->
    (∀ after, clear_missing other e mid after <-> after = final) ->
    let obj := if proxy then x else y in
    fntbl_entry client (impl_client_optional_item api) -∗
    optional_spec model runtime receiver owned unicode Item api -∗
    receiver p obj -∗ receiver q k -∗ runtime w None -∗
    WP call_pair client p q {{ v, receiver p obj ∗ receiver q k ∗
      ⌜val_to_loc v = Some NULL_loc⌝ ∗
      runtime (if proxy then final else mid) (if proxy then None else Some e) }}.
  Proof.
    intros Hx Hy Hexact Hraw Hmatch Hclear.
    destruct (callback_key_error tables miss exact other target w x y k e mid final
      Hx Hy Hexact Hraw Hmatch Hclear) as [Hdict Hproxy]. destruct proxy.
    - exact (wp_optional_item_at model runtime receiver owned unicode
        client api p q x k w _ _ Hproxy).
    - exact (wp_optional_item_at model runtime receiver owned unicode
        client api p q y k w _ _ Hdict).
  Qed.

  Lemma wp_proxy_callback_presence policy e mid final :
    target w x = Some y -> exact w y = true ->
    effect_at (lookup_value tables y k) w (Raised e) mid ->
    is_missing other Item e = true ->
    (∀ after, clear_missing other e mid after <-> after = final) ->
    fntbl_entry client (presence_client Item policy api) -∗
    presence_spec model runtime receiver unicode Item policy api -∗
    receiver p x -∗ receiver q k -∗ runtime w None -∗
    WP call_pair client p q {{ v, receiver p x ∗ receiver q k ∗
      ⌜val_to_Z v i32 = Some 0⌝ ∗ runtime final None }}.
  Proof.
    intros Hx Hexact Hraw Hmatch Hclear.
    refine (wp_slot_missing model runtime receiver unicode client api p q x k w Item policy
      e mid final I (forward_slot _ _ _ _ _ Hx) _ Hmatch Hclear).
    apply (forward_at _ _ _ _ y _ _ _ Hx). intros out after.
    rewrite (exact_get _ _ _ _ _ _ _ Hexact).
    exact (required_error tables miss w y k e mid Hraw out after).
  Qed.

  Lemma wp_proxy_hit policy value mid final :
    target w x = Some y -> exact w y = true ->
    effect_at (lookup_value tables y k) w (Returned (Some value)) mid ->
    (∀ after, discard_value other value mid after <-> after = final) ->
    fntbl_entry client (presence_client Item policy api) -∗
    presence_spec model runtime receiver unicode Item policy api -∗
    receiver p x -∗ receiver q k -∗ runtime w None -∗
    WP call_pair client p q {{ v, receiver p x ∗ receiver q k ∗
      ⌜val_to_Z v i32 = Some 1⌝ ∗ runtime final None }}.
  Proof.
    intros Hx Hexact Hraw Hdrop.
    refine (wp_hit_released model runtime receiver unicode client api p q x k w Item policy
      value mid final I _ Hdrop). apply (forward_hit _ _ _ _ y _ _ _ Hx).
    intros out after. rewrite (exact_get _ _ _ _ _ _ _ Hexact).
    exact (required_hit tables miss w y k value mid Hraw out after).
  Qed.
End Proxy.
