From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Truth Text Indexed BufferExports BufferAccess
  Memory ParseArgs ParseUnits ParseGuards ParseScalars ParseStrings ParseViews ParseChoice ParsePinned.
Require SnakeEyes.Runtime.ParseEncoded.
From SnakeEyes.Iris Require Import Contract BufferAccess ParseUnits ParseChoice.
From SnakeEyes.CAPI Require Import Ternary Stack StackThree Forward Branch Reference AsciiConversion
  BufferAccess ParseArgs ParseUnits ParseProfile ParseChoice ParsePinned.
Require SnakeEyes.CAPI.ParseGuards SnakeEyes.CAPI.ParseScalars SnakeEyes.CAPI.ParseViews
        SnakeEyes.CAPI.ParseEncoded.
From SnakeEyes.Examples.ParseMixed Require Import Code.
Local Open Scope string_scope.
Local Open Scope list_scope.

Section Clients.
  Context `{!refinedcG Σ} {W O B K T E : Type}.
  Variable vm : view_model W O B K T E.
  Variable sm : scalar_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable address : O -> loc.
  Variable start : B -> loc.
  Variable auxiliary : loc -> issued T O B -> iProp Σ.
  Variable ticket : T -> export_view O B -> iProp Σ.
  Local Notation access := (exports (sources vm)).
  Local Notation input := (λ h t, live_argument receiver h (Some t)).
  Local Notation model := (Runtime.ParseChoice.choice (buffers vm) (Runtime.ParseScalars.scalars sm)).
  Local Notation cells := (slot owned address start auxiliary ticket).
  Local Notation parser := (pinned_api vm sm runtime receiver owned address start auxiliary ticket).
  Local Notation drop := (release_api access runtime address start auxiliary ticket).

  Lemma wp_view_predicate client api :
    fntbl_entry client (impl_client_view_predicate api) -∗ parser api -∗ parser client.
  Proof.
    refine (wp_mixed abi model runtime receiver cells signature ["view";"test"] client api _ _);
      [done|check_forwarder].
  Qed.

  Variable gm : guard_model W O E.
  Variable type_ref : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable object_address : W -> O -> loc.

  Definition checked_api :=
    mixed_api (ParseChoice.combine guards abi) (Runtime.ParseChoice.choice (guarded gm) model) runtime receiver
      (mixed_slot (ParseGuards.guard_slot type_ref live object_address) cells)
      (inl true :: (inr <$> signature)).

  Lemma wp_checked_view client api :
    fntbl_entry client (impl_client_checked_view api) -∗ checked_api api -∗ checked_api client.
  Proof.
    refine (wp_mixed (ParseChoice.combine guards abi) (Runtime.ParseChoice.choice (guarded gm) model)
      runtime receiver (mixed_slot (ParseGuards.guard_slot type_ref live object_address) cells)
      (inl true :: (inr <$> signature)) ["cls";"item";"view";"test"] client api _ _);
      [done|check_forwarder].
  Qed.

  Variable em : Runtime.ParseEncoded.encoding_model W O E.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition copy_api :=
    mixed_api (ParseChoice.combine encoded abi) (Runtime.ParseChoice.choice (Runtime.ParseEncoded.encoded em) model)
      runtime receiver (mixed_slot (ParseEncoded.encoded_slot token) cells)
      (inl true :: (inr <$> signature)).

  Lemma wp_encoded_view client api :
    fntbl_entry client (impl_client_encoded_view api) -∗ copy_api api -∗ copy_api client.
  Proof.
    refine (wp_mixed (ParseChoice.combine encoded abi) (Runtime.ParseChoice.choice (Runtime.ParseEncoded.encoded em) model)
      runtime receiver (mixed_slot (ParseEncoded.encoded_slot token) cells)
      (inl true :: (inr <$> signature)) ["encoding";"copy";"n";"view";"test"] client api _ _);
      [done|check_forwarder].
  Qed.

  Definition post h f p t x y fmt w (v : val) :=
    (input h t ∗ name f fmt ∗ ∃ out after,
       ⌜pinned vm sm x y w out after ∧
         val_to_Z v i32 = Some (encode_result (truth_int IsTrue) (-1) out).1⌝ ∗
       runtime after (pending out) ∗
       match out with Returned _ => cleared_view p | Raised _ => view_space p end)%I.

  Theorem wp_pinned_truth client api release h f p t x y fmt w :
    Indexed.contents (arrays (arguments (sources vm))) TuplePayload w t = Some [x;y] ->
    matches_body [115;42;112] fmt -> route vm TextBuffer x w = Request false ->
    fntbl_entry client (impl_client_pinned_truth release api) -∗
    parser api -∗ drop release -∗ input h t -∗ name f fmt -∗ view_space p -∗ runtime w None -∗
    WP call_three client h (val_of_loc f.1) p {{ post h f p t x y fmt w }}.
  Proof.
    iIntros (Ht Hfmt Hr) "Hfn Hapi #Hdrop Hh Hfmt Hp Hw".
    iApply (wp_three_local (it_layout i32) "args" "fmt" "view" "result" with "Hfn");
      [done|done|done|].
    iIntros (a b c n Ha Hb Hc) "Ha Hb Hc Hn".
    iPoseProof (wp_test vm sm runtime receiver owned address start auxiliary ticket
      api h f p n t x y fmt w Ht Hfmt Hr with "Hapi Hh Hfmt Hp Hn Hw") as "H".
    iApply wps_goto. { rewrite /three_local_blocks lookup_fmap. reflexivity. }
    iNext. rewrite /subst_stmt /subst_l /subst /AddrOf /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
    iApply @wp_value. iApply (wp_wand with "H"). iIntros (v) "(Hh & Hfmt & H)".
    iDestruct "H" as "[(%Hv & Hn & Hp & H)|(%Hv & H)]".
    - iDestruct "H" as (e after Hfail) "Hw".
      iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc".
      iApply wps_if; first exact Hv. simpl.
      do 2 (iApply wps_goto; [rewrite lookup_fmap; reflexivity|iNext; simpl]).
      rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
      iApply wps_return. iFrame "Ha Hb Hc Hn Hh Hfmt".
      iExists (Raised e),after. by iFrame.
    - iDestruct "H" as (i acquired result ready [Hget Htruth]) "(Hp & Hn & Hw)".
      iApply wps_if; first exact Hv. simpl.
      iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply (wp_call_pointer _ _ _ _ Hc with "Hc"). iIntros "Hc".
      iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc".
      iPoseProof ("Hdrop" $! p i ready None with "Hp Hw") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (ignored) "[Hp H]".
      iDestruct "H" as (after Hrelease) "Hw".
      iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
      iDestruct "Hn" as "[%Hn Hn]". iDestruct "Hn" as (z Hz) "Hn".
      iApply (wp_int_local _ _ _ _ _ Hn Hz with "Hn"). iIntros "Hn".
      iPoseProof (forget_int _ _ _ _ Hn Hz with "Hn") as "Hn".
      iApply wps_return. iFrame "Ha Hb Hc Hn Hh Hfmt".
      iExists (Returned result),after. iFrame. iPureIntro. split; last done.
      apply pinned_success. by exists i,acquired,ready.
  Qed.
End Clients.
