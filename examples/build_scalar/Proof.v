From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Integral Text Codecs BuildScalar.
From SnakeEyes.Iris Require Import Temporary.
From SnakeEyes.CAPI Require Import Forward Unary Stack TemporaryInt Reference Integral CString Vararg BuildScalar.
From SnakeEyes.Examples.BuildScalar Require Import Code.
Require SnakeEyes.CAPI.VaList.
Local Open Scope string_scope.

Section Clients.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable im : integral_model W O E.
  Variable cm : codec_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Local Notation api := (scalar_api im cm runtime owned).

  Lemma wp_int client build :
    fntbl_entry client (impl_client_build_int build) -∗
    api (Number i32) build -∗ api (Number i32) client.
  Proof.
    refine (wp_forward_scalar im cm runtime owned (Number i32) "fmt" "value" client build _).
    check_forwarder.
  Qed.

  Lemma wp_uint client build :
    fntbl_entry client (impl_client_build_uint build) -∗
    api (Number u32) build -∗ api (Number u32) client.
  Proof.
    refine (wp_forward_scalar im cm runtime owned (Number u32) "fmt" "value" client build _).
    check_forwarder.
  Qed.

  Lemma wp_long client build :
    fntbl_entry client (impl_client_build_long build) -∗
    api (Number i64) build -∗ api (Number i64) client.
  Proof.
    refine (wp_forward_scalar im cm runtime owned (Number i64) "fmt" "value" client build _).
    check_forwarder.
  Qed.

  Lemma wp_ulong client build :
    fntbl_entry client (impl_client_build_ulong build) -∗
    api (Number u64) build -∗ api (Number u64) client.
  Proof.
    refine (wp_forward_scalar im cm runtime owned (Number u64) "fmt" "value" client build _).
    check_forwarder.
  Qed.

  Lemma wp_long_long client build :
    fntbl_entry client (impl_client_build_long_long build) -∗
    api (WideNumber true) build -∗ api (WideNumber true) client.
  Proof.
    refine (wp_forward_scalar im cm runtime owned (WideNumber true) "fmt" "value" client build _).
    check_forwarder.
  Qed.

  Lemma wp_ulong_long client build :
    fntbl_entry client (impl_client_build_ulong_long build) -∗
    api (WideNumber false) build -∗ api (WideNumber false) client.
  Proof.
    refine (wp_forward_scalar im cm runtime owned (WideNumber false) "fmt" "value" client build _).
    check_forwarder.
  Qed.
End Clients.

Local Open Scope list_scope.

Section Roundtrip.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable im : integral_model W O E.
  Variable cm : codec_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable release : O -> option E -> W -> W -> Prop.
  Local Notation create := (scalar_api im cm runtime owned (Number i32)).
  Local Notation extract := (narrow_spec im runtime receiver AsInt).
  Local Notation drop := (decref_spec runtime owned release).
  Local Notation borrow := (object_loan receiver owned wp_if_precond).
  Local Notation fmt := (λ (f : loc * Qp) a, cstring_fraction f.1 f.2 (spelling a)).

  (* The saved C result survives the release of the Python integer.
     Either path can return -1. Only construction can set an error. *)
  Definition roundtrip n :=
    Effects.chain (construct im MakeInt n) (λ x, Effects.cleanup release x (succeed n)).

  Lemma roundtrip_success n w m after :
    roundtrip n w (Returned m) after <->
    m = n /\ exists x mid,
      construct im MakeInt n w (Returned x) mid /\ release x None mid after.
  Proof.
    rewrite /roundtrip chain_returned. split.
    - intros (x & mid & Hmake & ready & [He ->] & Hdrop). injection He as ->. split; first done.
      by exists x,mid.
    - intros [-> (x & mid & Hmake & Hdrop)]. exists x,mid. split; first done. by exists mid.
  Qed.

  Lemma roundtrip_failure n w e after :
    roundtrip n w (Raised e) after <-> construct im MakeInt n w (Raised e) after.
  Proof.
    rewrite /roundtrip chain_raised. split; last by left.
    by intros [H|(x & mid & _ & ready & [Hbad _] & _)].
  Qed.

  Definition post f a n w v :=
    (fmt f a ∗ ∃ out after,
      ⌜roundtrip n w out after ∧ val_to_Z v i32 = Some (encode_result id (-1) out).1⌝ ∗
      runtime after (pending out))%I.

  Lemma start make read dec f a arg n w :
    (a = Runtime.BuildScalar.Byte ∨ a = UByte ∨ a = Short ∨ a = Int) ->
    val_to_Z arg i32 = Some n ->
    create make -∗ extract read -∗ drop dec -∗ borrow -∗ fmt f a -∗ runtime w None -∗
    WP Call (Val make) [Val f.1;Val arg] {{ integer_steps i32 (call_ptr read) dec (post f a n w) }}.
  Proof.
    iIntros (Ha Harg) "Hmake Hread #Hdrop #Hborrow Hf Hw".
    have Hactual : actual a n = VaList.Integer i32 n by destruct Ha as [-> | [-> | [-> | ->]]].
    have Hnumber : interpret a n = Runtime.BuildScalar.Number n by destruct Ha as [-> | [-> | [-> | ->]]].
    have Htag : classify (actual a n) = Number i32 by rewrite Hactual.
    have Hvalue : denotes arg (actual a n) by rewrite Hactual.
    iPoseProof (wp_scalar im cm runtime owned _ make f a arg n w Htag Hvalue
      with "Hmake Hf Hw") as "H".
    iApply (wp_wand with "H"). iIntros (z) "[Hf H]".
    iDestruct "H" as ([x|e] mid [Hstep Hresult]) "[Hobj Hw]";
      rewrite /scalar /= Hnumber in Hstep.
    - rewrite Hnumber in Hresult. destruct Hresult as [_ Hpayload].
      iDestruct "Hobj" as (h [Hz Hnz]) "Hobj".
      iDestruct ("Hborrow" with "Hobj") as "(Htest & Hh & Hclose)".
      iExists h. iSplit; first done. iFrame "Htest". iRight. iSplit; first done.
      iPoseProof (wp_checked_known im runtime receiver AsInt read h x mid n
        with "Hread Hh Hw") as "H"; [done|done|exact (val_to_Z_in_range _ _ _ Harg)|].
      iApply (wp_wand with "H"). iIntros (v) "(%Hv & Hh & Hw)".
      iSplit; first by iPureIntro; exists n.
      iPoseProof ("Hclose" with "Hh") as "Hobj".
      iPoseProof ("Hdrop" $! (val_of_loc h) (Some x) mid None with "[Hobj] Hw") as "H".
      { iExists h. iFrame. iPureIntro. split; [apply val_to_of_loc|done]. }
      iApply (wp_wand with "H"). iIntros (_) "H". iDestruct "H" as (after Hrelease) "Hw".
      iFrame "Hf". iExists (Returned n),after. iFrame. iPureIntro. split; last done.
      exists (Returned x),mid. split; first done. by exists mid.
    - iDestruct "Hobj" as %Hnull. iExists NULL_loc. iSplit; first done.
      iSplitR; first iApply wp_if_precond_null. iLeft. iSplit; first done.
      iFrame "Hf". iExists (Raised e),mid. iFrame. iPureIntro. split; last done.
      by exists (Raised e),mid.
  Qed.

  Theorem wp_roundtrip client make builder read dec f a arg n w :
    (a = Runtime.BuildScalar.Byte ∨ a = UByte ∨ a = Short ∨ a = Int) ->
    val_to_Z arg i32 = Some n ->
    fntbl_entry client (impl_client_roundtrip read dec make) -∗
    fntbl_entry make (impl_client_build_int builder) -∗
    create builder -∗ extract read -∗ drop dec -∗ borrow -∗ fmt f a -∗ runtime w None -∗
    WP Call (Val client) [Val f.1;Val arg] {{ post f a n w }}.
  Proof.
    iIntros (Ha Harg) "Hfn Hmake Hapi Hread Hdrop Hborrow Hf Hw".
    iPoseProof (wp_int im cm runtime owned make builder with "Hmake Hapi") as "Hmake".
    iPoseProof (start make read dec f a arg n w Ha Harg
      with "Hmake Hread Hdrop Hborrow Hf Hw") as "Hstart".
    iApply (wp_call (val_of_loc client) [val_of_loc f.1;arg] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length.
      constructor; first exact (val_to_Z_length _ _ _ Harg). done.
    - iNext. iIntros (params ls Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_cons_inv_r with "Hlocals") as (v rest ->) "[Hv Hrest]".
      iDestruct (big_sepL2_cons_inv_r with "Hrest") as (c tail ->) "[Hc Htail]".
      iDestruct (big_sepL2_nil_inv_r with "Htail") as %->.
      inversion Hlayout as [|s ? t1 ? Hs H1]; subst.
      inversion H1 as [|b ? t2 ? Hb H2]; subst. inversion H2; subst.
      simpl. iDestruct "Hargs" as "(Hs & Hb & _)".
      iExists (λ r, (s ↦|void*| ∗ b ↦|it_layout i32| ∗ v ↦|it_layout i32| ∗ c ↦|void*| ∗
        post f a n w r)%I).
      iSplitL "Hs Hb Hv Hc Hstart"; last first.
      { iIntros (r) "(Hs & Hb & Hv & Hc & Hr)". by iFrame. }
      iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Hs with "Hs"). iIntros "Hs".
      iApply (wp_int_local _ _ _ _ _ Hb Harg with "Hb"). iIntros "Hb".
      iDestruct (forget_pointer _ _ Hs with "Hs") as "Hs".
      iDestruct (forget_int _ _ _ _ Hb Harg with "Hb") as "Hb".
      iApply (wp_wand with "Hstart"). iIntros (z) "H".
      iApply (wps_choose_temporary i32 (call_ptr read) dec (post f a n w) with "Hc H"). iSplit.
      + iIntros "Hc Hnull".
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind.
        iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
        iApply wps_return. by iFrame.
      + iIntros (h Hc) "Hc Hcheck".
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind. iApply (wp_call_pointer _ _ _ _ Hc with "Hc"). iIntros "Hc".
        iApply (wp_wand with "Hcheck"). iIntros (r) "Hsaved".
        iApply (wps_save_release i32 dec (post f a n w) _ _ _ _ _ _ Hc with "Hc Hv Hsaved").
        iIntros "Hc Hv Hpost". by iFrame.
  Qed.

  Corollary wp_minus_one client make builder read dec f arg w :
    val_to_Z arg i32 = Some (-1) ->
    fntbl_entry client (impl_client_roundtrip read dec make) -∗
    fntbl_entry make (impl_client_build_int builder) -∗
    create builder -∗ extract read -∗ drop dec -∗ borrow -∗ fmt f Int -∗ runtime w None -∗
    WP Call (Val client) [Val f.1;Val arg] {{ v,
      ⌜val_to_Z v i32 = Some (-1)⌝ ∗ fmt f Int ∗
      ((∃ x mid after, ⌜construct im MakeInt (-1) w (Returned x) mid ∧ release x None mid after⌝ ∗
          runtime after None) ∨
       (∃ e after, ⌜construct im MakeInt (-1) w (Raised e) after⌝ ∗ runtime after (Some e))) }}.
  Proof.
    iIntros (Harg) "Hfn Hmake Hapi Hread Hdec Hborrow Hf Hw".
    iPoseProof (wp_roundtrip client make builder read dec f Int arg (-1) w
      with "Hfn Hmake Hapi Hread Hdec Hborrow Hf Hw") as "H"; [by right; right; right|done|].
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as ([n|e] after [Hrun Hv]) "Hw".
    - apply roundtrip_success in Hrun as [-> (x & mid & Hmade & Hdrop)].
      iSplit; first done. iLeft. iExists x,mid,after. by iFrame.
    - apply roundtrip_failure in Hrun. iSplit; first done. iRight. iExists e,after. by iFrame.
  Qed.
End Roundtrip.
