From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Dictionary Lookup.
From SnakeEyes.Iris Require Import Contract.
Require SnakeEyes.Iris.Lookup.
From SnakeEyes.CAPI Require Import Binary Reference Status Binding ObjectCall Keyed.

Section Lookup.
  Context `{!refinedcG Σ}.
  Context {World Object Exception : Type}.
  Variable model : lookup_model World Object Exception.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver owned_ref : loc -> Object -> iProp Σ.
  (* The attribute API requires a Unicode name. Item keys can be arbitrary. *)
  Variable unicode : World -> Object -> Prop.
  Definition valid_key := Iris.Lookup.valid_key unicode.

  Definition get_post kind p q obj key w v : iProp Σ :=
    (receiver p obj ∗ receiver q key ∗ ∃ out after,
      ⌜get model kind obj key w out after⌝ ∗ new_ref_result runtime owned_ref out after v)%I.

  Definition get_spec kind (api : loc) : iProp Σ :=
    (□ ∀ p q obj key w, ⌜valid_key kind w key⌝ -∗
       receiver p obj -∗ receiver q key -∗ runtime w None -∗
       WP call_pair api p q {{ get_post kind p q obj key w }})%I.

  Definition presence_post kind policy p q obj key w v : iProp Σ :=
    (receiver p obj ∗ receiver q key ∗ ∃ out after,
      ⌜presence model kind obj key w policy out after⌝ ∗
      int_result runtime bool_code out after v)%I.

  Definition presence_spec kind policy (api : loc) : iProp Σ :=
    (□ ∀ p q obj key w, ⌜valid_key kind w key⌝ -∗
       receiver p obj -∗ receiver q key -∗ runtime w None -∗
       WP call_pair api p q {{ presence_post kind policy p q obj key w }})%I.

  Theorem get_spec_equiv kind api :
    get_spec kind api ⊣⊢ Iris.Lookup.get_spec model runtime receiver unicode kind
      (object_binding owned_ref (key_expr api)).
  Proof.
    exact (object_keyed_equiv runtime receiver owned_ref receiver
      (Iris.Lookup.valid unicode kind) (get model kind) api).
  Qed.

  Theorem presence_spec_equiv kind policy api :
    presence_spec kind policy api ⊣⊢ Iris.Lookup.presence_spec model runtime receiver unicode
      kind policy (int_binding bool_code (key_expr api)).
  Proof.
    exact (int_keyed_equiv runtime receiver receiver (Iris.Lookup.valid unicode kind)
      (λ x k w, presence model kind x k w policy) bool_code api).
  Qed.

  Lemma wp_reporting_presence kind api p q obj key w :
    valid_key kind w key ->
    presence_spec kind ReportUnraisable api -∗ receiver p obj -∗ receiver q key -∗ runtime w None -∗
    WP call_pair api p q {{ v, receiver p obj ∗ receiver q key ∗ ∃ (b : bool) after,
      ⌜presence model kind obj key w ReportUnraisable (Returned b) after⌝ ∗
      ⌜val_to_Z v i32 = Some (if b then 1 else 0)⌝ ∗ runtime after None }}.
  Proof.
    iIntros (Hkey) "Hapi Hp Hq Hw". iEval (rewrite presence_spec_equiv) in "Hapi".
    iPoseProof (Iris.Lookup.run_reporting_presence model runtime receiver unicode kind
      (int_binding bool_code (key_expr api)) p q obj key w Hkey with "Hapi Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out Hz) "($ & $ & H)". iDestruct "H" as (b after [-> Hstep]) "Hw".
    iExists b, after. by iFrame.
  Qed.

  Lemma wp_checked_presence kind api p q obj key w :
    valid_key kind w key ->
    presence_spec kind Propagate api -∗ receiver p obj -∗ receiver q key -∗ runtime w None -∗
    WP call_pair api p q {{ v, receiver p obj ∗ receiver q key ∗ ∃ out after,
      ⌜presence model kind obj key w Propagate out after ∧
       (val_to_Z v i32 = Some 0 -> optional_lookup model kind obj key w (Returned None) after)⌝ ∗
      int_result runtime bool_code out after v }}.
  Proof.
    iIntros (Hkey) "Hapi Hp Hq Hw". iEval (rewrite presence_spec_equiv) in "Hapi".
    iPoseProof (Iris.Lookup.run_checked_presence model runtime receiver unicode kind
      (int_binding bool_code (key_expr api)) p q obj key w Hkey with "Hapi Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out Hz) "($ & $ & H)". iDestruct "H" as (after [Hstep Hmiss]) "Hw".
    iExists out, after. rewrite int_result_equiv. iFrame. iSplit; last done.
    iPureIntro. split; [done|]. intros Hzero. apply Hmiss.
    destruct out as [[]|]; simpl in Hz; congruence.
  Qed.

  Definition optional_post kind p q obj key w out after v : iProp Σ :=
    (receiver p obj ∗ receiver q key ∗ ⌜optional_lookup model kind obj key w out after⌝ ∗
      let '(value, err) := encode_result id None out in
      optional_ref owned_ref value v ∗ runtime after err)%I.

  (* A writable, possibly uninitialized output slot is initialized on all
     three paths. Only a successful hit transfers a strong reference. *)
  Definition optional_spec kind (api : loc) : iProp Σ :=
    (□ ∀ (p q slot : loc) obj key w, ⌜valid_key kind w key⌝ -∗
       receiver p obj -∗ receiver q key -∗ runtime w None -∗ slot ↦|void*| -∗
       WP Call (Val api) [Val p; Val q; Val slot] {{ status, ∃ out after (ptr : loc),
         ⌜val_to_Z status i32 = Some (optional_status out)⌝ ∗ slot ↦ val_of_loc ptr ∗
         optional_post kind p q obj key w out after (val_of_loc ptr) }})%I.

  Theorem optional_spec_equiv kind api :
    optional_spec kind api ⊣⊢ Iris.Lookup.optional_spec model runtime receiver unicode kind
      (optional_entry owned_ref api).
  Proof.
    iSplit.
    - iIntros "#Hapi !>" (p q x k w Hvalid) "Hp Hq Hw". iIntros (slot) "Hslot".
      iApply (wp_wand with "(Hapi [//] Hp Hq Hw Hslot)"). iIntros (v) "H".
      iDestruct "H" as (out after ptr Hz) "(Hslot & Hp & Hq & %Hstep & H)".
      iExists out, ptr. iFrame "Hslot". iSplit; first done.
      destruct out; iDestruct "H" as "[$ Hw]"; iExists after; by iFrame.
    - iIntros "#Hapi !>" (p q slot x k w Hvalid) "Hp Hq Hw Hslot".
      iPoseProof ("Hapi" with "[//] Hp Hq Hw") as "H".
      iApply (wp_wand with "(H Hslot)"). iIntros (v) "H".
      iDestruct "H" as (out ptr Hz) "(Hslot & Hptr & H)".
      iDestruct "H" as (after Hstep) "[[Hp Hq] Hw]". iExists out, after, ptr.
      rewrite /optional_post. destruct out; by iFrame.
  Qed.

  Lemma wp_exact_item (tables : dict_model World Object Exception) api p q slot x k w :
    dictionary_route model tables w x ->
    optional_spec Item api -∗ receiver p x -∗ receiver q k -∗ runtime w None -∗ slot ↦|void*| -∗
    WP Call (Val api) [Val p; Val q; Val slot] {{ v,
      receiver p x ∗ receiver q k ∗ optional_result runtime owned_ref (lookup_value tables x k w) slot v }}.
  Proof.
    iIntros (Hroute) "Hapi Hp Hq Hw Hslot". iEval (rewrite optional_spec_equiv) in "Hapi".
    iPoseProof (Iris.Lookup.run_exact_item model runtime receiver unicode tables
      (optional_entry owned_ref api) p q x k w Hroute with "Hapi Hp Hq Hw") as "H".
    iApply (wp_wand with "(H Hslot)"). iIntros (v) "H".
    iDestruct "H" as (out ptr Hz) "(Hslot & Hptr & H)".
    iDestruct "H" as (after Hstep) "[[$ $] Hw]". iExists out, after, ptr.
    destruct out; by iFrame.
  Qed.
End Lookup.
