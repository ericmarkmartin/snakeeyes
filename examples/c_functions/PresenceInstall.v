From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Constants Lookup BuiltinHasattr Interop.
From SnakeEyes.Iris Require Import Contract Effects Methods ItemCalls Interop.
From SnakeEyes.CAPI Require Import Lookup Constants.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame PairFrame HasattrGuard PairEntry GuardedPair.
From SnakeEyes.Examples.Lookup Require Import Code.
From SnakeEyes.Examples.Constants Require Import Code.
From SnakeEyes.Examples.CFunctions Require Import PresenceClients.

Module PresenceInstall.
  Section Install.
    Context `{!refinedcG Σ}.
    Context {W Id : Type}.
    Variable strings : text_model W Id Id.
    Variable known : W -> Id -> bool.
    Variable api : expression_runtime W Id.
    Variable constants : constant_model W Id Id.
    Variable model : lookup_model W Id Id.
    Variable runtime : W -> option Id -> iProp Σ.
    Variable receiver owned : loc -> Id -> iProp Σ.
    Variable live : W -> Id -> Prop.
    Variable address : W -> Id -> loc.
    Variable root : Id -> iProp Σ.
    Variable encode : Id -> loc.
    Local Notation valid := (GuardedPair.unicode strings).
    Local Notation calls := (GuardedPair.calls strings known api).
    Local Notation args := (Id * list Id)%type.
    Variable guard : binding Σ args (destination Empty_set unit).
    Variable fallback : binding Σ args (api_result Id Id).

    Definition optimized check get :=
      item_selection guard (GuardedPair.dispatch
        (PairEntry.entry encode (CPresence.entry constants check get)) fallback).

    (* Each invocation begins in its own current world. The guard
       sees the actual callable and both already evaluated operands.
       A miss makes the original call, including arity and type errors. *)
    Theorem install check get check_api get_api :
      Hasattr.evidence strings known api constants model ->
      (∀ x, root x -∗ receiver (encode x) x ∗ (receiver (encode x) x -∗ root x)) ->
      (∀ p x, owned p x -∗ root x) ->
      resolution calls runtime root guard -∗
      GuardedPair.on_miss strings known api runtime root fallback -∗
      fntbl_entry check (impl_client_has_attr_checked check_api) -∗
      presence_spec model runtime receiver valid Attribute Propagate check_api -∗
      fntbl_entry get (impl_client_constant get_api) -∗
      constant_spec constants runtime owned live address StrongConstant get_api -∗
      item_call_spec runtime root (positional_refs root) root (call_object api)
        (optimized check get).
    Proof.
      intros Hbuiltin Hloan Hown. iIntros "#Hg #Hmiss #Hcheck #Hp #Hget #Hc".
      iApply (GuardedPair.install strings known api with "Hg [] Hmiss").
      have Hroute : PairEntry.routed (λ w _, valid w)
          (BuiltinPresence.read constants model) calls (NativeEntry tt).
      { apply GuardedPair.route. intros w f x n Hf Hn out t.
        by rewrite (Hbuiltin _ _ _ _ Hf Hn). }
      iApply (CPresence.selected constants model runtime receiver owned valid live address
        calls (NativeEntry tt) root encode check get check_api get_api
        Hroute Hloan Hown with "Hcheck Hp Hget Hc").
    Qed.

    (* The frame has no hidden table entries. The caller's original
       loans suffice even when the callable changes or the saved
       arguments alias one another. *)
    Theorem execute check get check_api get_api code n f keep x w :
      Hasattr.evidence strings known api constants model ->
      (∀ x, root x -∗ receiver (encode x) x ∗ (receiver (encode x) x -∗ root x)) ->
      (∀ p x, owned p x -∗ root x) ->
      resolution calls runtime root guard -∗
      GuardedPair.on_miss strings known api runtime root fallback -∗
      fntbl_entry check (impl_client_has_attr_checked check_api) -∗
      presence_spec model runtime receiver valid Attribute Propagate check_api -∗
      fntbl_entry get (impl_client_constant get_api) -∗
      constant_spec constants runtime owned live address StrongConstant get_api -∗
      root code -∗ positional_refs root [n;f;keep;x] -∗ runtime w None -∗
      run_effect runtime (optimized check get) (f,[x;n])
        (frame_execution (PairFrame.body code) api [n;f;keep;x]) w
        (λ out _, root code ∗ positional_refs root [n;f;keep;x] ∗ success_refs root out).
    Proof.
      iIntros (Hbuiltin Hloan Hown) "#Hg #Hmiss #Hcheck #Hp #Hget #Hc Hcode Hxs Hw".
      iApply (PairFrame.execute with "[] Hcode Hxs Hw").
      by iApply (install _ _ _ _ Hbuiltin Hloan Hown with "Hg Hmiss Hcheck Hp Hget Hc").
    Qed.
  End Install.
End PresenceInstall.
