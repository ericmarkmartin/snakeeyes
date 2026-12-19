From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Methods CallFrame.
From SnakeEyes.CAPI Require Import Unary Reference.
From SnakeEyes.CPython Require Import MethodDispatch
  SlotTpCallFrame SlotTpCallInvoke SlotTpCall.

Section Model.
  Context `{!refinedcG Σ} {W Slot E A : Type} `{Countable Id}.
  Variable methods : method_model W Id Slot E.
  Variable invoke : method_target Id -> A -> effect W Id E.
  Variable missing : Id -> effect W Id E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable target : loc -> method_target Id -> iProp Σ.
  Variable args : loc -> loc -> A -> iProp Σ.
  (* Optional information about the exact returned bytes. Use True for
     an ordinary object contract, or require canonical pointer encodings
     when the surrounding caller preserves this stronger property. *)
  Variable returns : val -> Prop.
  Variable e : st_symbols.
  Variable t : loc.
  Local Notation action := (framed_method methods invoke call_name missing).

  (* Keep the exact argument handles across both descriptor preparation
     and target release. The interpretation can describe a positional
     sequence, or a packed tuple and dictionary with stable identities. *)
  Definition st_outcome p x a k input w v :=
    (receiver p x ∗ args a k input ∗ ⌜returns v⌝ ∗ object_post runtime owned (action x input w) v)%I.

  Definition st_target_live :=
    (□ ∀ m plan w, target m plan -∗ runtime w None -∗ loc_in_bounds m 0)%I.

  Definition st_invocation p x m plan a k input w :=
    (⌜recorded_target x plan⌝ -∗
      receiver p x -∗ target m plan -∗ args a k input -∗ runtime w None -∗
      WP st_apply e (method_unbound plan) t m p a k {{ v,
        receiver p x ∗ target m plan ∗ args a k input ∗ ⌜returns v⌝ ∗
        object_post runtime owned (invoke plan input w) v }})%I.

  Definition st_invoke_spec :=
    (□ ∀ p x m plan a k input w, st_invocation p x m plan a k input w)%I.

  Lemma st_keep_result out mid v :
    new_ref_result runtime owned out mid v -∗
    ⌜is_Some (val_to_loc v)⌝ ∗ runtime mid (pending out) ∗
    (∀ after, runtime after (pending out) -∗ new_ref_result runtime owned out after v).
  Proof.
    destruct out as [z|err].
    - iIntros "[Href $]". iDestruct "Href" as (r [Hv Hnz]) "Hz".
      iSplit; first by eauto. iIntros (after) "$". iExists r. by iFrame.
    - iIntros "[%Hv $]". iSplit; first by eauto. by iIntros (after) "$".
  Qed.

  Lemma st_selected_at p x a k input w u m plan mid :
    lookup_step methods call_name x w (Some (Returned plan)) mid ->
    recorded_target x plan ->
    st_target_live -∗ st_invocation p x m plan a k input mid -∗
    drop_target_spec methods runtime target (st_dec e) -∗
    u ↦ method_test plan -∗ receiver p x -∗ target m plan -∗
    args a k input -∗ runtime mid None -∗
    st_ready e t p a k u (st_outcome p x a k input w) (val_of_loc m).
  Proof.
    intros Hlookup Hrecord. rewrite /lookup_step in Hlookup.
    destruct (find_special (method_attrs methods) call_name w x) as [d|] eqn:Hfind;
      last by destruct Hlookup.
    destruct Hlookup as (first & [= <-] & Hprepare).
    iIntros "#Hlive Hinvoke #Hdrop Hu Hp Htarget Ha Hw".
    iAssert (loc_in_bounds m 0) as "#Hbounds".
    { by iApply ("Hlive" with "Htarget Hw"). }
    iRight. iExists m,(method_unbound plan). iFrame "Hu Hbounds". iSplit; first done.
    iApply (wp_wand with "(Hinvoke [] Hp Htarget Ha Hw)"); first done.
    iIntros (v) "(Hp & Htarget & Ha & %Hreturn & Hanswer)".
    iDestruct "Hanswer" as (out result Hinvoke) "Hnew".
    iDestruct (st_keep_result with "Hnew")
      as "(%Hv & Hw & Hrestore)". iSplit; first done.
    iApply (wp_wand with "(Hdrop Htarget Hw)"). iIntros (ignored) "H".
    iDestruct "H" as (after Hdrop) "Hw".
    iFrame "Hp Ha". iSplit; first done. iExists out,after. iSplit.
    - iPureIntro. rewrite /framed_method Hfind. exists (Returned plan),mid.
      split; first done. by exists result.
    - by iApply ("Hrestore" with "Hw").
  Qed.

  Lemma st_selected p x a k input w u m plan mid :
    lookup_step methods call_name x w (Some (Returned plan)) mid ->
    recorded_target x plan ->
    st_target_live -∗ st_invoke_spec -∗ drop_target_spec methods runtime target (st_dec e) -∗
    u ↦ method_test plan -∗ receiver p x -∗ target m plan -∗
    args a k input -∗ runtime mid None -∗
    st_ready e t p a k u (st_outcome p x a k input w) (val_of_loc m).
  Proof.
    iIntros (Hlookup Hrecord) "Hlive #Hinvoke Hdrop Hu Hp Htarget Ha Hw".
    iApply (st_selected_at p x a k input w u m plan mid Hlookup Hrecord with
      "Hlive [] Hdrop Hu Hp Htarget Ha Hw").
    iApply "Hinvoke".
  Qed.
End Model.
