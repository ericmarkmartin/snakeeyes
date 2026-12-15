From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Indexed BufferLayout BufferExports
  BufferAccess ParseArgs ParseUnits ParsePair ParseStrings ParseViews ViewRollback.
From SnakeEyes.Iris Require Import Contract BufferAccess ParseUnits ParseViews.
From SnakeEyes.CAPI Require Import Ternary Stack StackThree Branch Reference Ssize
  AsciiConversion BufferAccess BufferField ParseArgs ParseUnits ParseProfile PointerCasts ParseViews.
From SnakeEyes.Examples.ParseViews Require Import Code.
Local Open Scope string_scope.
Local Open Scope list_scope.

Section Clients.
  Context `{!refinedcG Σ} {W O B K T E : Type}.
  Variable m : view_model W O B K T E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable address : O -> loc.
  Variable start : B -> loc.
  Variable auxiliary : loc -> issued T O B -> iProp Σ.
  Variable ticket : T -> export_view O B -> iProp Σ.
  Local Notation access := (exports (sources m)).
  Local Notation parser := (view_api m runtime receiver owned address start auxiliary ticket).
  Local Notation forward := (wp_forward_views m runtime receiver owned address start auxiliary ticket).
  Local Notation input := (λ h t, live_argument receiver h (Some t)).
  Local Notation drop := (release_api access runtime address start auxiliary ticket).
  Local Notation cell := (slot owned address start auxiliary ticket).
  Local Notation py_buffer := struct___cerbty_unnamed_tag_835.

  Lemma wp_export client api :
    fntbl_entry client (impl_client_export api) -∗
    parser [Character] api -∗ parser [Character] client.
  Proof.
    apply (forward [Character] [("view",true)] client api); [done|check_wrapper].
  Qed.

  Lemma wp_views client api :
    fntbl_entry client (impl_client_views api) -∗
    parser [Descriptor;Untyped] api -∗ parser [Descriptor;Untyped] client.
  Proof.
    apply (forward [Descriptor;Untyped] [("first",false);("second",true)] client api);
      [done|check_wrapper].
  Qed.

  Lemma wp_three_views client api :
    fntbl_entry client (impl_client_three_views api) -∗
    parser [Descriptor;Character;Untyped] api -∗ parser [Descriptor;Character;Untyped] client.
  Proof.
    apply (forward [Descriptor;Character;Untyped]
      [("first",false);("second",true);("third",true)] client api); [done|check_wrapper].
  Qed.

  Theorem wp_export_size client api release h f p t x fmt w :
    Indexed.contents (arrays (arguments (sources m))) TuplePayload w t = Some [x] ->
    matches_body [121;42] fmt ->
    fntbl_entry client (impl_client_export_size release api) -∗
    parser [Character] api -∗ drop release -∗
    input h t -∗ name f fmt -∗ view_space p -∗ runtime w None -∗
    WP call_three client h (val_of_loc f.1) p {{ v, input h t ∗ name f fmt ∗
      ∃ out after, ⌜size_during_export access x w out after ∧
        index_value v (encode_result id (-1) out).1⌝ ∗
      runtime after (pending out) ∗
      match out with Returned _ => cleared_view p | Raised _ => view_space p end }}.
  Proof.
    iIntros (Ht Hfmt) "Hfn Hapi #Hdrop Hh Hfmt Hp Hw".
    iApply (wp_three_local (it_layout ssize_t) "args" "fmt" "view" "result" with "Hfn");
      [done|done|done|].
    iIntros (a b c q Ha Hb Hc) "Ha Hb Hc Hq".
    iPoseProof (wp_read m runtime receiver owned address start auxiliary ticket
      api h f p t x fmt w Ht Hfmt with "Hapi Hh Hfmt Hp Hw") as "Hcall".
    iApply wps_goto. { rewrite /three_local_blocks lookup_fmap. reflexivity. }
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_pass ("view",true) _ _ _ Hc with "Hc"). iIntros "Hc".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
    iApply (wp_wand with "Hcall"). iIntros (v) "(Hh & Hfmt & H)".
    iDestruct "H" as (out Hz) "H". iDestruct "H" as (mid Hget) "[Hw Hp]".
    iApply (wps_if _ _ _ _ _ _ _ _ Hz). destruct out as [i|e]; simpl.
    - iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. rewrite /subst_stmt /subst_l /subst /=. iDestruct "Hp" as "[Hfields Hticket]".
      wps_bind. iApply (wp_length_field address start auxiliary py_buffer _ _ _ _
        eq_refl (ex_intro _ 2%nat eq_refl) eq_refl Hc with "Hc Hfields").
      iIntros (len Hlen) "Hc Hfields".
      iApply (wps_store _ _ _ (IntOp ssize_t) with "Hq"); first exact (val_to_Z_length _ _ _ Hlen).
      iIntros (Hq) "Hq". wps_bind.
      iApply (wp_call_pointer _ _ _ _ Hc with "Hc"). iIntros "Hc".
      iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc".
      iPoseProof ("Hdrop" $! p i mid None with "[$Hfields $Hticket] Hw") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (ignored) "[Hp H]".
      iDestruct "H" as (after Hrelease) "Hw".
      iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
      iApply (wp_int_local _ _ _ _ _ Hq Hlen with "Hq"). iIntros "Hq".
      iPoseProof (forget_int _ _ _ _ Hq Hlen with "Hq") as "Hq".
      iApply wps_return. iFrame "Ha Hb Hc Hq Hh Hfmt".
      iExists (Returned (export_length (registration i))), after. iFrame.
      iPureIntro. split; last done. apply size_success. by exists i,mid.
    - iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind. iApply wp_operand.
      iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
      iApply (wp_cast_int _ _ (i2v (-1) ssize_t) (-1)); [done|done|]. iNext.
      iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc".
      iApply wps_return. iFrame "Ha Hb Hc Hq Hh Hfmt".
      iExists (Raised e), mid. iFrame. iPureIntro. split; last done. by apply size_failure.
  Qed.

  (* If the final writable request fails, both previous tickets have
     been consumed before the client's caller regains its storage. *)
  Theorem wp_rollback client api h f p q d t x y z w :
    Indexed.contents (arrays (arguments (sources m))) TuplePayload w t = Some [x;y;z] ->
    reaches_error m x y z w ->
    fntbl_entry client (impl_client_three_views api) -∗
    parser [Descriptor;Character;Untyped] api -∗
    input h t -∗ name f [115;42;121;42;119;42] -∗
    view_space p -∗ view_space q -∗ view_space d -∗ runtime w None -∗
    WP Call (Val client) [Val h;Val f.1;Val p;Val q;Val d] {{ v,
      ⌜val_to_Z v i32 = Some 0⌝ ∗ input h t ∗ name f [115;42;121;42;119;42] ∗
      cleared_view p ∗ cleared_view q ∗ view_space d ∗
      ∃ i j e after, ⌜ordered m x y z w i j e after⌝ ∗ runtime after (Some e) }}.
  Proof.
    iIntros (Ht Hreach) "Hfn Hapi Ht Hfmt Hp Hq Hd Hw".
    iPoseProof (wp_three_views with "Hfn Hapi") as "Hclient".
    iPoseProof (wp_exact_for spread (shape [Descriptor;Character;Untyped])
      (buffers m) runtime input cell (λ _ _, profile (buffers m) 3)
      client h f [(TextBuffer,p);(ReadBuffer,q);(WriteBuffer,d)] t three [x;y;z]
      [115;42;121;42;119;42] w Ht eq_refl
      ltac:(rewrite /profile /valid /body /three /=; repeat split; try done; try lia; by left)
      eq_refl
      with "Hclient Ht Hfmt [Hp Hq Hd] Hw") as "H".
    { rewrite /fresh /three /=. by iFrame. }
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (r after [Hv Hrun]) "[Hs Hw]".
    apply (ordered_rollback m x y z w r after Hreach) in Hrun as (i & j & e & -> & Horder).
    iDestruct "Hs" as "([_ Hp] & [_ Hq] & [_ Hd] & _)".
    iSplit; first done. iFrame "Hp Hq Hd". iExists i,j,e,after. by iFrame.
  Qed.

  (* A successful z*w* can hand back just one ticket. The first
     descriptor is initialized but has no owner. *)
  Theorem wp_none_then_write client api h f p q t x y w i mid :
    Indexed.contents (arrays (arguments (sources m))) TuplePayload w t = Some [x;y] ->
    is_none (sources m) x = true ->
    (forall out after, acquire access y 1 w out after -> out = Returned i /\ after = mid) ->
    fntbl_entry client (impl_client_views api) -∗ parser [Descriptor;Untyped] api -∗
    input h t -∗ name f [122;42;119;42] -∗
    view_space p -∗ view_space q -∗ runtime w None -∗
    WP Call (Val client) [Val h;Val f.1;Val p;Val q] {{ v,
      ⌜val_to_Z v i32 = Some 1 ∧ readonly (contents i) = false⌝ ∗
      input h t ∗ name f [122;42;119;42] ∗ empty_buffer owned p ∗
      active (view_fields address start auxiliary) ticket q i ∗ runtime mid None }}.
  Proof.
    iIntros (Ht Hnone Hget) "Hfn Hapi Ht Hfmt Hp Hq Hw".
    iPoseProof (wp_views with "Hfn Hapi") as "Hclient".
    iPoseProof (wp_two spread (shape [Descriptor;Untyped]) (buffers m) runtime input cell
      client h f (OptionalBuffer,p) (WriteBuffer,q) t OptionalBuffer WriteBuffer x y
      [122;42;119;42] w Ht (or_introl eq_refl) eq_refl
      with "Hclient Ht Hfmt [Hp] [Hq] Hw") as "H"; try by iFrame.
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (r after [Hv Hrun]) "[Hs Hw]".
    have Hfirst : forall out ready, convert m OptionalBuffer x w out ready ->
      out = Returned (NullView,true) /\ ready = w.
    { intros out ready. by rewrite (none_view _ _ _ _ _ Hnone). }
    have Hsecond : forall out ready, convert m WriteBuffer y w out ready ->
      out = Returned (Exported i,true) /\ ready = mid.
    { intros [[v' b]|[partial e]] ready Hstep.
      - apply write_success in Hstep as (j & -> & -> & Hj & _).
        by destruct (Hget _ _ Hj) as [[= ->] ->].
      - apply write_failure in Hstep as (_ & prior & failed & _ & Hbad & _).
        by destruct (Hget _ _ Hbad) as [Hbad' _]. }
    destruct (both_steps (buffers m) OptionalBuffer WriteBuffer x y w NullView true w
      (Exported i) true mid r after Hfirst Hsecond Hrun) as (-> & -> & _ & Hwrite).
    apply (write_success m) in Hwrite as (j & [= <-] & _ & _ & Hro).
    iDestruct "Hs" as "([_ Hp] & [_ Hq] & _)". by iFrame.
  Qed.
End Clients.
