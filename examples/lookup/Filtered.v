From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Dictionary Lookup FilteredLookup.
From SnakeEyes.CAPI Require Import Binary Status Lookup.
From SnakeEyes.Examples.Lookup Require Import Code Proof.

Section Clients.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : lookup_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable unicode : W -> O -> Prop.
  Variable client api p q : loc.
  Variable x k : O.
  Variable w : W.

  Lemma wp_presence_finish kind policy raw mid final next :
    valid_key unicode kind w k ->
    effect_at (optional_lookup model kind x k) w raw mid ->
    effect_at (finish_presence model policy raw) mid final next ->
    fntbl_entry client (presence_client kind policy api) -∗
    presence_spec model runtime receiver unicode kind policy api -∗
    receiver p x -∗ receiver q k -∗ runtime w None -∗
    WP call_pair client p q {{ v, receiver p x ∗ receiver q k ∗
      int_result runtime bool_code final next v }}.
  Proof.
    iIntros (Hvalid Hraw Hfinish) "Hfn Hapi Hp Hq Hw".
    iPoseProof (wp_presence_client model runtime receiver unicode kind policy client api
      p q x k w Hvalid with "Hfn Hapi Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (out after Hstep) "H".
    apply (check_optional_at model _ policy _ _ _ _ _ Hraw) in Hstep.
    destruct (proj1 (Hfinish out after) Hstep) as [-> ->]. iExact "H".
  Qed.

  (* An exception subclass recognized as a miss runs cleanup first.
     Its post-cleanup world is visible even on checked false. *)
  Lemma wp_slot_missing kind policy e mid next :
    valid_key unicode kind w k ->
    direct_lookup model kind w x = None ->
    effect_at (get model kind x k) w (Raised e) mid ->
    is_missing model kind e = true ->
    (∀ after, clear_missing model e mid after <-> after = next) ->
    fntbl_entry client (presence_client kind policy api) -∗
    presence_spec model runtime receiver unicode kind policy api -∗
    receiver p x -∗ receiver q k -∗ runtime w None -∗
    WP call_pair client p q {{ v, receiver p x ∗ receiver q k ∗
      ⌜val_to_Z v i32 = Some 0⌝ ∗ runtime next None }}.
  Proof.
    intros Hvalid Hslot Hget Hmiss Hclear.
    apply (wp_presence_finish kind policy (Returned None) next (Returned false) next Hvalid).
    - by eapply optional_slot_missing; eassumption.
    - by intros out after.
  Qed.

  Lemma wp_hit_released kind policy value mid next :
    valid_key unicode kind w k ->
    effect_at (optional_lookup model kind x k) w (Returned (Some value)) mid ->
    (∀ after, discard_value model value mid after <-> after = next) ->
    fntbl_entry client (presence_client kind policy api) -∗
    presence_spec model runtime receiver unicode kind policy api -∗
    receiver p x -∗ receiver q k -∗ runtime w None -∗
    WP call_pair client p q {{ v, receiver p x ∗ receiver q k ∗
      ⌜val_to_Z v i32 = Some 1⌝ ∗ runtime next None }}.
  Proof.
    intros Hvalid Hraw Hdrop.
    apply (wp_presence_finish kind policy _ _ (Returned true) next Hvalid Hraw).
    intros out after. by rewrite /finish_presence Hdrop.
  Qed.

  (* If a key callback inside exact-dict lookup raises KeyError, the
     checked client sees that error even though the ordinary item path
     would classify KeyError as absence. *)
  Variable tables : dict_model W O E.

  Lemma wp_exact_callback_error e mid :
    dictionary_route model tables w x ->
    effect_at (lookup_value tables x k) w (Raised e) mid ->
    fntbl_entry client (impl_client_has_item_checked api) -∗
    presence_spec model runtime receiver unicode Item Propagate api -∗
    receiver p x -∗ receiver q k -∗ runtime w None -∗
    WP call_pair client p q {{ v, receiver p x ∗ receiver q k ∗
      ⌜val_to_Z v i32 = Some (-1)⌝ ∗ runtime mid (Some e) }}.
  Proof.
    intros Hroute Herr.
    apply (wp_presence_finish Item Propagate (Raised e) mid (Raised e) mid I).
    - intros out after. by rewrite (exact_item _ _ _ _ _ Hroute) Herr.
    - by intros out after.
  Qed.

  Lemma wp_exact_callback_reported e mid next :
    dictionary_route model tables w x ->
    effect_at (lookup_value tables x k) w (Raised e) mid ->
    (∀ after, report model e mid after <-> after = next) ->
    fntbl_entry client (impl_client_has_item api) -∗
    presence_spec model runtime receiver unicode Item ReportUnraisable api -∗
    receiver p x -∗ receiver q k -∗ runtime w None -∗
    WP call_pair client p q {{ v, receiver p x ∗ receiver q k ∗
      ⌜val_to_Z v i32 = Some 0⌝ ∗ runtime next None }}.
  Proof.
    intros Hroute Herr Hreport.
    apply (wp_presence_finish Item ReportUnraisable (Raised e) mid (Returned false) next I).
    - intros out after. by rewrite (exact_item _ _ _ _ _ Hroute) Herr.
    - intros out after. by rewrite /finish_presence Hreport.
  Qed.
End Clients.
