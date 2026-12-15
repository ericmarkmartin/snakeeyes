From caesium Require Import proofmode.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace DictStorage DictStorageLookup
  GraphProxy Lookup LookupProgram ProxyIndex.
From SnakeEyes.CAPI Require Import Binary Status Reference Lookup.
From SnakeEyes.Examples.Lookup Require Import Code Proof Filtered Proxy.

Section Storage.
  Context `{!refinedcG Σ, Countable Id}.
  Variable config : proxy_config Id.
  Variable key_error : Id.
  Local Notation full := (snapshot (Id:=Id)).
  Local Notation script := (program config key_error).
  Local Notation semantics := (model script).
  Variable runtime : full -> option Id -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable unicode : full -> Id -> Prop.
  Variable client api p q : loc.
  Variable w : dictionary_world Id.
  Variable rs : gmultiset Id.
  Variable x y k : Id.
  Hypothesis Htarget : GraphProxy.target config w x = Some y.
  Hypothesis Hexact : exact_table w y = true.
  Local Notation value := (value_at w y k).

  Lemma wp_proxy_promote v :
    value = Some v ->
    fntbl_entry client (impl_client_item api) -∗
    get_spec semantics runtime receiver owned unicode Item api -∗
    receiver p x -∗ receiver q k -∗ runtime (w,rs) None -∗
    WP call_pair client p q {{ r, receiver p x ∗ receiver q k ∗
      optional_ref owned (Some v) r ∗ runtime (w,rs ⊎ {[+ v +]}) None }}.
  Proof.
    intros Hv. have Hrun := read_at script x k (w,rs).
    rewrite (hit config key_error w rs x y k v Htarget Hexact Hv) in Hrun.
    exact (wp_item_at semantics runtime receiver owned unicode client api p q x k (w,rs)
      _ _ Hrun).
  Qed.

  Lemma wp_proxy_raise :
    value = None ->
    fntbl_entry client (impl_client_item api) -∗
    get_spec semantics runtime receiver owned unicode Item api -∗
    receiver p x -∗ receiver q k -∗ runtime (w,rs) None -∗
    WP call_pair client p q {{ r, receiver p x ∗ receiver q k ∗
      ⌜val_to_loc r = Some NULL_loc⌝ ∗ runtime (w,rs) (Some key_error) }}.
  Proof.
    intros Hv. have Hrun := read_at script x k (w,rs).
    rewrite (miss config key_error w rs x y k Htarget Hexact Hv) in Hrun.
    exact (wp_item_at semantics runtime receiver owned unicode client api p q x k (w,rs)
      _ _ Hrun).
  Qed.

  Lemma wp_proxy_optional :
    fntbl_entry client (impl_client_optional_item api) -∗
    optional_spec semantics runtime receiver owned unicode Item api -∗
    receiver p x -∗ receiver q k -∗ runtime (w,rs) None -∗
    WP call_pair client p q {{ r, receiver p x ∗ receiver q k ∗
      optional_ref owned value r ∗ runtime (w,retain rs value) None }}.
  Proof.
    have Hrun := optional_at script x k (w,rs).
    rewrite (current config key_error w rs x y k Htarget Hexact) in Hrun.
    exact (wp_optional_item_at semantics runtime receiver owned unicode client api p q x k
      (w,rs) _ _ Hrun).
  Qed.

  Lemma wp_proxy_presence policy :
    fntbl_entry client (presence_client Item policy api) -∗
    presence_spec semantics runtime receiver unicode Item policy api -∗
    receiver p x -∗ receiver q k -∗ runtime (w,rs) None -∗
    WP call_pair client p q {{ r, receiver p x ∗ receiver q k ∗
      ⌜val_to_Z r i32 = Some (if has_key w y k then 1 else 0)⌝ ∗ runtime (w,rs) None }}.
  Proof.
    iIntros "Hfn Hapi Hp Hq Hw".
    iPoseProof (wp_presence_client semantics runtime receiver unicode Item policy client api
      p q x k (w,rs) I with "Hfn Hapi Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (r) "($ & $ & H)".
    iDestruct "H" as (out last Hstep) "H".
    have Hrun := check_at script policy x k (w,rs).
    rewrite (checked config key_error w rs x y k policy Htarget Hexact) in Hrun.
    destruct (proj1 (Hrun _ _) Hstep) as [-> ->]. iExact "H".
  Qed.
End Storage.
