From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Truth Text Indexed BufferExports BufferAccess
  ParseArgs ParseUnits ParseScalars ParseStrings ParseViews ParseChoice ParsePinned
  ParseGrouping ParseNested ParseGroupTruth ParseLostItem.
From SnakeEyes.Iris Require Import Contract BufferAccess ParseUnits ParseChoice ParseNested.
From SnakeEyes.CAPI Require Import Forward Reference AsciiConversion BufferAccess ParseArgs ParseUnits
  ParseProfile ParseChoice ParsePinned ParseNested.
Require SnakeEyes.CAPI.ParseScalars.
From SnakeEyes.Examples.ParseMixed Require Import Code.
Local Open Scope string_scope.
Local Open Scope list_scope.

Section Clients.
  Context `{!refinedcG Σ} {W O B K T E : Type} {max : Z}.
  Variable ops : sequence_ops W O E max.
  Variable vm : view_model W O B K T E.
  Variable sm : scalar_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable address : O -> loc.
  Variable start : B -> loc.
  Variable auxiliary : loc -> issued T O B -> iProp Σ.
  Variable ticket : T -> export_view O B -> iProp Σ.
  Local Notation input := (λ h t, live_argument receiver h (Some t)).
  Local Notation model := (Runtime.ParseChoice.choice (buffers vm) (Runtime.ParseScalars.scalars sm)).
  Local Notation via := (tuple ops (immediate model) model).
  Local Notation spec := (nested (inl TextBuffer) (inr Predicate)).

  (* Both selected conversions set their own exceptions. A missing
     sequence member instead requires a delayed diagnostic. *)
  Definition selected a d s :=
    (⌜a = inl TextBuffer ∨ a = inr Predicate⌝ ∗ slot owned address start auxiliary ticket a d s)%I.
  Local Notation parser := (group_api abi model runtime receiver selected via signature).

  Lemma wp_forward_nested client api :
    fntbl_entry client (impl_client_view_predicate api) -∗ parser api -∗ parser client.
  Proof.
    refine (wp_forward_group abi model runtime receiver selected via signature ["view";"test"]
      client api _ _); [done|check_forwarder].
  Qed.

  (* Acquisition succeeds before the failing lookup. The registered
     view stays live through clearing and dropping the child. On return
     the descriptor has a null owner and the int retains its old bytes. *)
  Theorem wp_missing_item client api h f t x p q old fmt w i :
    Indexed.contents (arrays (arguments (sources vm))) TuplePayload w t = Some [x] ->
    matches_body [40;115;42;40;112;41;41] fmt ->
    loses_child ops model (inl TextBuffer) x w (inl (Exported i)) true ->
    fntbl_entry client (impl_client_view_predicate api) -∗ parser api -∗ input h t -∗ name f fmt -∗
    view_space p -∗ ParseScalars.saved i32 q old -∗ runtime w None -∗
    WP Call (Val client) [Val h;Val f.1;Val p;Val q] {{ v,
      ⌜val_to_Z v i32 = Some 0⌝ ∗ input h t ∗ name f fmt ∗
      cleared_view p ∗ ParseScalars.saved i32 q old ∗ ∃ e after,
        ⌜lost_child ops model (inl TextBuffer) x w (inl (Exported i)) true e after⌝ ∗
        runtime after (Some e) }}.
  Proof.
    iIntros (Ht Hfmt Hlost) "Hfn Hapi Hh Hf Hp Hq Hw".
    have Hvld : valid model spec fmt.
    { rewrite /valid /nested /=. repeat split; try done; lia. }
    iPoseProof (wp_forward_nested with "Hfn Hapi") as "H".
    iPoseProof (wp_group abi model runtime receiver selected via signature client h f
      (nested (inl TextBuffer,inl (TextBuffer,p)) (inr Predicate,inr (Predicate,q,old)))
      t fmt w Hvld eq_refl with "H Hh Hf [Hp Hq] Hw") as "H".
    { rewrite /ParseUnits.fresh /selected /=. iFrame. repeat iSplit; iPureIntro; auto. }
    iApply (wp_wand with "H"). iIntros (v) "(Hh & Hf & H)".
    iDestruct "H" as (r after [Hv Hrun]) "[Hd Hw]".
    apply (tuple_one ops _ model _ _ _ _ _ _ Ht) in Hrun.
    apply (failed_lookup ops model (inl TextBuffer) (inr Predicate) _ _ _ _ _ _ Hlost)
      in Hrun as (e & -> & Hfail).
    iDestruct "Hd" as "([_ [_ Hp]] & [_ [_ Hq]] & _)".
    iFrame "Hh Hf Hp Hq". iSplit; first done. iExists e,after. by iFrame.
  Qed.
End Clients.
