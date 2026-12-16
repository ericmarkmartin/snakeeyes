From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Calls Interop NativeExamples.
From SnakeEyes.Iris Require Import Contract Effects Methods Adoption ItemCalls Interop.
From SnakeEyes.CAPI Require Import Unary Stack Reference Binding Calls CFunctions Interop.
From SnakeEyes.Examples.CFunctions Require Import Code Proof.

Section Native.
  Context `{!refinedcG Σ} {W Id E Frame : Type}.
  Variable m : call_semantics W Id E Frame callback.
  Variable public : call_model W Id E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> Id -> iProp Σ.
  Local Notation hold := (held pointer_value owned).
  Local Notation unbound := (meth_o runtime owned (val_of_loc NULL_loc)).
  Local Notation recursive := (noargs_spec public runtime (reference owned) owned).

  Lemma echo_body fn retain :
    unary_entry m (NativeEntry Echo) succeed ->
    fntbl_entry fn (impl_client_echo retain) -∗ incref_spec runtime owned owned retain -∗
    body_spec m runtime hold (NativeEntry Echo) (unbound fn).
  Proof.
    iIntros (Hecho) "Hfn Hinc".
    iApply (from_unbound m runtime owned (λ _ _, True) (λ _ _, NULL_loc)
      (λ _ x, succeed x) Echo fn Hecho).
    by iApply (wp_echo with "Hfn Hinc").
  Qed.

  Lemma relay_body fn api :
    noargs_agree m public -> unary_entry m (NativeEntry Relay) (relay m) ->
    fntbl_entry fn (impl_client_relay api) -∗ ▷ recursive api -∗
    body_spec m runtime hold (NativeEntry Relay) (unbound fn).
  Proof.
    iIntros (Hpublic Hrelay) "Hfn Hcall".
    iApply (from_unbound m runtime owned (λ _ _, True) (λ _ _, NULL_loc)
      (λ _ x, apply_call public x None None) Relay fn).
    - intros f xs w Hk. destruct (Hrelay _ _ _ Hk) as (x & Hxs & Hentry).
      exists x. split; first done. intros out after. rewrite Hpublic. apply Hentry.
    - by iApply (wp_relay with "Hfn Hcall").
  Qed.
End Native.

Section Link.
  Context `{!refinedcG Σ} {W Id E Frame : Type}.
  Variable identify : Id -> W -> destination Frame callback.
  Variable execute : Frame -> positional W Id E.
  Variable fallback : positional W Id E.
  Local Notation m := (registry identify execute fallback).
  Variable public : call_model W Id E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> Id -> iProp Σ.
  Local Notation hold := (held pointer_value owned).
  Local Notation kind := (destination Frame callback).
  Local Notation args := (Id * list Id)%type.
  Local Notation entry := (binding Σ args (api_result Id E)).
  Variable read : binding Σ args kind.
  Variable frames : Frame -> entry.
  Variable other : entry.
  Variable echo relay_fn : loc.

  Definition bodies (dest : kind) : entry :=
    match dest with
    | PythonFrame frame => frames frame
    | NativeEntry Echo => meth_o runtime owned (val_of_loc NULL_loc) echo
    | NativeEntry Relay => meth_o runtime owned (val_of_loc NULL_loc) relay_fn
    | OtherEntry => other
    end.
  Definition linked := item_selection read bodies.
  Local Notation linked_spec := (call_spec m runtime hold linked).

  (* A runtime exposing the no-argument API supplies this direction of
     the inter-language call. The concrete caller below takes a real
     Caesium step before using it. *)
  Definition reentry api :=
    (□ (linked_spec -∗ noargs_spec public runtime (reference owned) owned api))%I.

  Theorem link_callbacks retain api :
    noargs_agree m public ->
    resolution m runtime hold read -∗
    (□ ∀ frame, ▷ linked_spec -∗
      body_spec m runtime hold (PythonFrame frame) (frames frame)) -∗
    (□ (▷ linked_spec -∗ body_spec m runtime hold OtherEntry other)) -∗
    fntbl_entry echo (impl_client_echo retain) -∗
    incref_spec runtime owned owned retain -∗
    fntbl_entry relay_fn (impl_client_relay api) -∗ reentry api -∗
    linked_spec.
  Proof.
    iIntros (Hpublic) "#Hread #Hframes #Hother #Hecho #Hinc #Hrelay #Hreentry".
    iApply (link_recursive m runtime hold read bodies with "Hread").
    iIntros "!>" ([frame|[|]|]) "#IH".
    - by iApply "Hframes".
    - iApply (echo_body with "Hecho Hinc"). apply registered_echo.
    - iApply (relay_body _ _ _ _ _ _ Hpublic with "Hrelay").
      + apply registered_relay.
      + iNext. by iApply "Hreentry".
    - by iApply "Hother".
  Qed.

  Corollary call_echo f x w :
    identify f w = NativeEntry Echo ->
    linked_spec -∗ hold f -∗ hold x -∗ runtime w None -∗
    run linked (f,[x]) (λ out, ⌜out = Returned x⌝ ∗ hold f ∗ hold x ∗ hold x ∗ runtime w None)%I.
  Proof.
    intros Hf. apply (run_echo m runtime hold linked (NativeEntry Echo)).
    - apply registered_echo.
    - by rewrite select_one.
  Qed.

  Corollary call_relay f x w frame :
    identify f w = NativeEntry Relay -> identify x w = PythonFrame frame ->
    linked_spec -∗ hold f -∗ hold x -∗ runtime w None -∗
    run_effect runtime linked (f,[x]) (execute frame x []) w
      (λ out _, hold f ∗ hold x ∗ success_refs hold out).
  Proof.
    intros Hf Hx. apply (run_nested_frame m runtime hold linked Relay f x w frame).
    - apply registered_relay.
    - by rewrite select_one.
    - by rewrite /registry /= /select_entry Hx.
  Qed.
End Link.
