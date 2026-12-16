From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Conversion.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Reference Conversion.
From SnakeEyes.Examples.Conversion Require Import Code.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {World Object Exception : Type}.
  Variable model : conversion_model World Object Exception.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver owned_ref : loc -> Object -> iProp Σ.

  Definition convert_client op :=
    match op with
    | AsIndex => impl_client_index
    | AsLong => impl_client_long
    | AsFloat => impl_client_float
    end.

  Lemma wp_convert_client op client api p o w :
    fntbl_entry client (convert_client op api) -∗
    conversion_spec model runtime receiver owned_ref op api -∗ receiver p o -∗ runtime w None -∗
    WP call_ptr client p {{ conversion_post runtime receiver owned_ref p o (convert_call model op o w) }}.
  Proof.
    iIntros "Hfn #Hapi Hp Hw".
    destruct op; iApply (wp_forward_ptr with "Hfn"); iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_base_client client api p i radix o w :
    val_to_Z i i32 = Some radix ->
    fntbl_entry client (impl_client_to_base api) -∗
    base_spec model runtime receiver owned_ref api -∗ receiver p o -∗ runtime w None -∗
    WP call_index client p i {{ conversion_post runtime receiver owned_ref p o (base_call model o radix w) }}.
  Proof.
    iIntros (Hi) "Hfn #Hapi Hp Hw". iApply (wp_forward_int i32 _ _ _ _ radix with "Hfn"); first done.
    iApply ("Hapi" $! p i radix o w with "[] Hp Hw"). done.
  Qed.

  Lemma wp_index_size_client client api p q o err w :
    valid_error model w err ->
    fntbl_entry client (impl_client_number_ssize api) -∗ index_size_spec model runtime receiver api -∗
    receiver p o -∗ live_argument receiver q err -∗ runtime w None -∗
    WP call_pair client p q {{ index_size_post model runtime receiver p q o err w }}.
  Proof.
    iIntros (Hvalid) "Hfn #Hapi Hp Hq Hw". iApply (wp_forward_pair with "Hfn").
    iApply ("Hapi" with "[] Hp Hq Hw"). done.
  Qed.

  Lemma wp_exact_conversion_client op client api p x w :
    conversion_path op (feature model w x) = AlreadyExact ->
    fntbl_entry client (convert_client op api) -∗
    conversion_spec model runtime receiver owned_ref op api -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗ optional_ref owned_ref (Some x) v ∗ runtime w None }}.
  Proof.
    iIntros (Hexact) "Hfn Hapi Hp Hw".
    iPoseProof (wp_convert_exact model runtime receiver owned_ref op api p x w Hexact
      with "Hapi Hp Hw") as "H". destruct op; by iApply (wp_forward_ptr with "Hfn H").
  Qed.

  Lemma wp_invalid_base_client client api p i n x w :
    val_to_Z i i32 = Some n -> ¬ valid_base n ->
    fntbl_entry client (impl_client_to_base api) -∗
    base_spec model runtime receiver owned_ref api -∗ receiver p x -∗ runtime w None -∗
    WP call_index client p i {{ v, receiver p x ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      ∃ e after, ⌜invalid_base model n w e after⌝ ∗ runtime after (Some e) }}.
  Proof.
    iIntros (Hi Hbad) "Hfn Hapi Hp Hw". iApply (wp_forward_int i32 _ _ _ _ n with "Hfn"); first done.
    by iApply (wp_bad_radix with "Hapi Hp Hw").
  Qed.

  Lemma wp_clip_client client api p x w n mid :
    (∀ out after, index_value model x w out after -> out = Returned n ∧ after = mid) ->
    fntbl_entry client (impl_client_number_ssize api) -∗ index_size_spec model runtime receiver api -∗
    receiver p x -∗ runtime w None -∗
    WP call_pair client p NULL_loc {{ v, ⌜val_to_Z v ssize_t = Some (clip_index (max_int ssize_t) n)⌝ ∗
      receiver p x ∗ runtime mid None }}.
  Proof.
    iIntros (Hknown) "Hfn Hapi Hp Hw". iApply (wp_forward_pair with "Hfn").
    iPoseProof (wp_index_clipped model runtime receiver api p NULL_loc x w n mid Hknown
      with "Hapi Hp [//] Hw") as "H".
    iApply (wp_wand with "H"). by iIntros (v) "($ & $ & _ & $)".
  Qed.

  Lemma wp_index_raised_client client api p q x err w e mid :
    valid_error model w err ->
    (∀ out after, index_value model x w out after -> out = Raised e ∧ after = mid) ->
    fntbl_entry client (impl_client_number_ssize api) -∗ index_size_spec model runtime receiver api -∗
    receiver p x -∗ live_argument receiver q err -∗ runtime w None -∗
    WP call_pair client p q {{ v, ⌜val_to_Z v ssize_t = Some (-1)⌝ ∗
      receiver p x ∗ live_argument receiver q err ∗ runtime mid (Some e) }}.
  Proof.
    iIntros (Hvalid Hknown) "Hfn Hapi Hp Hq Hw". iApply (wp_forward_pair with "Hfn").
    by iApply (wp_index_raised model runtime receiver api p q x err w e mid
      with "Hapi Hp Hq Hw").
  Qed.
End Clients.

From SnakeEyes.CAPI Require Import CheckedPointer Stack WithTemporary RadixRoundTrip.
Local Open Scope string_scope.

Section RoundTrip.
  Context `{!refinedcG Σ}.

  (* Preserve the text handle through the UTF-8 pointer test. Even the
     NULL path from that test has to release the live text object. *)
  Theorem wp_roundtrip_steps client make fetch parse drop p i b Φ :
    val_to_Z i i32 = Some b ->
    fntbl_entry client (impl_client_base_roundtrip parse make fetch drop) -∗
    WP call_index make p i {{ after_format fetch parse drop Φ }} -∗
    WP call_index client p i {{ Φ }}.
  Proof.
    iIntros (Hi) "Hfn Hstart". have Hv := val_to_Z_length _ _ _ Hi.
    iApply (wp_call (val_of_loc client) [val_of_loc p; i] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length. constructor; [exact Hv|constructor].
    - iNext. iIntros (params ls Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_cons_inv_r with "Hlocals") as (v rest ->) "[Hv Hrest]".
      iDestruct (big_sepL2_cons_inv_r with "Hrest") as (a tail ->) "[Ha Htail]".
      iDestruct (big_sepL2_cons_inv_r with "Htail") as (c last ->) "[Hc Hlast]".
      iDestruct (big_sepL2_nil_inv_r with "Hlast") as %->.
      inversion Hlayout as [|s ? t1 ? Hs H1]; subst.
      inversion H1 as [|j ? t2 ? Hj H2]; subst. inversion H2; subst.
      simpl. iDestruct "Hargs" as "(Hs & Hj & _)".
      iExists (λ r, (s ↦|void*| ∗ j ↦|it_layout i32| ∗ v ↦|void*| ∗ a ↦|void*| ∗
        c ↦|void*| ∗ Φ r)%I).
      iSplitL "Hs Hj Hv Ha Hc Hstart"; last first.
      { iIntros (r) "(Hs & Hj & Hv & Ha & Hc & Hr)". by iFrame. }
      iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local with "Hs"); first done. iIntros "Hs".
      iApply (wp_int_local _ _ _ _ _ Hj Hi with "Hj"). iIntros "Hj".
      iDestruct (forget_int _ _ _ _ Hj Hi with "Hj") as "Hj".
      iDestruct (forget_pointer _ _ Hs with "Hs") as "Hs".
      iApply (wp_wand with "Hstart"). iIntros (z) "H".
      iApply (wps_pointer_branch with "Hc H"). iSplit.
      + iIntros "Hc Hnull".
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_return. by iFrame.
      + iIntros (h Hc) "Hc Hget".
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_ptr_local with "Hc"); first done. iIntros "Hc".
        iApply @wp_value. simpl.
        iApply (wp_wand with "Hget"). iIntros (bytes) "H".
        iApply (wps_pointer_branch with "Ha H"). iSplit.
        * iIntros "Ha Hdrop".
          iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
          iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
          iNext. simpl. wps_bind. iApply (wp_call_pointer with "Hc"); first done. iIntros "Hc".
          iDestruct (forget_pointer _ _ Hc with "Hc") as "Hc".
          iApply (wp_wand with "Hdrop"). iIntros (u) "Hnull".
          iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
          iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
          iNext. iApply wps_return. by iFrame.
        * iIntros (k Ha) "Ha Hparse".
          iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
          iNext. simpl. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
          iApply (wp_ptr_local with "Ha"); first done. iIntros "Ha".
          iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
          iApply @wp_value. simpl. iApply @wp_value. simpl.
          iApply (wp_wand with "Hparse"). iIntros (r) "Hsaved".
          iApply (wps_save_pointer drop Φ _ _ _ _ _ _ Hc with "Hc Hv Hsaved").
          iIntros "Hc Hv Hpost". by iFrame.
  Qed.
End RoundTrip.

From SnakeEyes.Runtime Require Import Effects RetryOnce IntegralMethods NumberLong.
From SnakeEyes.Iris Require Import ReuseInput.
From SnakeEyes.CAPI Require Import Forward Exception Retry NumberLong.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition long_params := [("receiver",PtrOp)].

Lemma retry_body clear api :
  retries long_params "item" (impl_client_long_retry clear api) clear api.
Proof. unfold long_params. check_retry. Qed.

Section RetryLong.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable p : integral_methods W O E.
  Variable other : O -> effect W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable loan owned : loc -> O -> iProp Σ.
  Variable dismiss : E -> W -> W -> Prop.

  Lemma wp_long_retry client clear api h x w :
    fntbl_entry client (impl_client_long_retry clear api) -∗
    long_spec p other runtime loan owned api -∗ clear_spec runtime dismiss clear -∗
    owned_test owned wp_if_precond -∗ loan h x -∗ runtime w None -∗
    WP call_ptr client h {{ conversion_post runtime loan owned h x
      (retry_once (number_long p other x) dismiss w) }}.
  Proof.
    rewrite long_equiv. iIntros "Hfn #Hapi Hclear Htest Hx Hw".
    iApply (Retry.wp_retry_at runtime owned (number_long p other x) dismiss api [val_of_loc h]
      w (loan h x) long_params "item" _ client clear (retry_body clear api)
      with "Hfn [] Hclear Htest Hx Hw").
    - check_arguments.
    - iIntros "!>" (fresh _) "Hx Hw". by iApply ("Hapi" with "Hx Hw").
  Qed.
End RetryLong.
