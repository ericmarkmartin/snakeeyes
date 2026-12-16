From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Construction Capsules ObservedFill FallibleBuild.
From SnakeEyes.Iris Require Import Contract ObserverAccess ObservedFill SavedRetry.
From SnakeEyes.CAPI Require Import OutputBytes Unary Binary Ternary Branch Binding CheckedPointer
  Reference Construction CancelBuild FallibleBuild Capsules Ssize Status Exception SavedRetry.
From SnakeEyes.Examples.Construction Require Import Code Witness Setup Proof.

Local Open Scope Z_scope.

Section Client.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : construction_model W O E.
  Variable caps : capsule_model W O loc E.
  Variable ptr : O -> loc.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owns : loc -> O -> iProp Σ.
  Variable building : array_kind -> loc -> O -> list (option O) -> iProp Σ.
  Variable foreign : capsule loc -> iProp Σ.
  Variable cell observer : loc.
  Local Notation storage := (capsule_storage foreign).
  Local Notation borrow := (loan receiver).
  Local Notation argument := (live_argument receiver).
  Local Notation slot := (building TuplePayload).

  Definition read_back y := (∃ v, cell ↦ v ∗ ⌜val_to_loc v = Some (ptr y)⌝)%I.

  Local Notation writable original := (output_bytes void* original cell).

  Definition permissions_at original p x y :=
    observer_resources model caps ptr cell observer runtime pointer_value wp_if_precond
      argument (incoming owns) owns building storage (writable original) read_back p x y.

  Local Notation post original := (observed_post model caps ptr cell observer runtime
    borrow owns building (writable original) read_back).
  Local Notation step x y := (observed_fill model caps ptr cell observer x y).

  Definition fill_services client :=
    (∃ make setctx arm drop retain fill api,
      fntbl_entry client (impl_client_observed_fill make setctx arm drop retain fill observer) ∗
      fntbl_entry fill (impl_client_tuple_fill api) ∗
      capsule_new_spec caps runtime owns foreign make ∗
      setter_spec caps runtime receiver foreign ContextField setctx ∗
      setter_spec caps runtime receiver foreign DestructorField arm ∗
      fill_spec model runtime owns building TuplePayload api ∗
      newref_spec runtime receiver owns retain ∗ publish model runtime owns building)%I.

  (* Every control-flow check uses the decoded status of the preceding
     call. The ordinary stealing setter is shared by the two writes.
     The separate access protocol accounts for the observer's lifetime. *)
  Theorem wp_observed_fill_api_at original client p q x y w :
    raw_arg p (Some (ptr x)) -> raw_arg cell (Some cell) -> raw_arg observer (Some observer) ->
    fill_services client -∗ permissions_at original p x y -∗
    slot p x [None] -∗ borrow q y -∗ writable original -∗ runtime w None -∗
    run (int_binding status_code (witness_call client q cell)) p (post original p q x y w).
  Proof.
    iIntros (Hp Hcell Hobserver) "Hservices Hresources Hb Hq Hcell Hw".
    iDestruct "Hservices" as (make setctx arm drop retain fill api)
      "(Hfn & Hforward & Hmake & Hctx & Harm & Hset & Hretain & Hpublish)".
    iPoseProof (wp_fill model runtime owns building TuplePayload with "Hforward Hset") as "Hfill".
    iEval (rewrite fill_spec_equiv) in "Hfill".
    iEval (rewrite retain_item_spec_equiv) in "Hretain".
    iPoseProof (run_observed_fill model caps ptr cell observer runtime pointer_value
      wp_if_precond argument borrow (incoming owns) owns building storage (writable original) read_back
      index_value raw_arg
      (projected_binding (λ a, call_three make a.1.1 (val_of_loc a.1.2) a.2) id)
      (int_binding status_code (λ a, call_pair setctx a.1 a.2))
      (int_binding status_code (λ a, call_pair arm a.1 a.2))
      (fill_entry fill) (projected_binding (call_ptr retain) id)
      (i2v 0 i64) cell observer p q p NULL_loc x y w eq_refl Hp (val_to_of_loc _)
      Hcell Hobserver with "Hmake Hctx Harm Hfill Hretain Hpublish Hresources Hb Hq Hcell Hw") as "H".
    iApply (wp_setup_checked with "Hfn").
    iApply (wp_wand with "H"). iIntros (v) "[(Hv & %e & Hpost)|H]".
    - iLeft. iFrame "Hv". iExists (Raised e). by iFrame.
    - iDestruct "H" as (h Hv) "[Htest H]". iRight. iExists h. iFrame "Htest". iSplit; first done.
      do 3 (iApply (wp_wand with "H"); iIntros (?) "(%out & % & %Heq & H)";
        subst out; iSplit; first done).
      iApply (wp_wand with "H"). iIntros (u) "[%Hu H]".
      destruct Hu as [Hu Hnz]. change (val_to_loc u = Some q) in Hu.
      destruct (val_of_to_loc _ _ Hu) as [->|[_ ->]]; last done.
      by iFrame.
  Qed.

  Variable reclaim : array_kind -> O -> Z -> W -> W -> Prop.

  Definition observer_grant original y w : iProp Σ :=
    (∀ p x mid, ⌜Construction.create model TuplePayload 1 w (Returned x) mid⌝ -∗
      slot p x [None] -∗ ⌜raw_arg p (Some (ptr x))⌝ ∗ slot p x [None] ∗
        permissions_at original p x y)%I.

  (* Install the observer only after the tuple constructor provides
     a fresh address. The failure path leaves the input loan and cell
     with the caller and discards exactly the still-vacant tuple. *)
  Theorem wp_witness_from_apis_at original client make new fill drop q y w :
    raw_arg cell (Some cell) -> raw_arg observer (Some observer) ->
    fntbl_entry client (impl_client_tuple_witness drop fill make) -∗
    fntbl_entry make (impl_client_tuple_new new) -∗
    create_spec model runtime building TuplePayload new -∗
    discard_vacant_spec reclaim runtime building TuplePayload drop -∗
    fill_services fill -∗
    observer_grant original y w -∗
    borrow q y -∗ writable original -∗ runtime w None -∗
    WP call_pair client q cell
      {{ build_result model reclaim (λ x, step x y) runtime owns TuplePayload [y]
         (borrow q y ∗ writable original)%I (λ _, borrow q y ∗ read_back y)%I w }}.
  Proof.
    iIntros (Hcell Hobserver) "Hfn Hmake Hnew Hdrop Hservices Hperm Hq Hcell Hw".
    iApply (wp_tuple_witness_api model reclaim (λ x, step x y) runtime owns building
      (borrow q y ∗ writable original)%I (λ _, borrow q y ∗ read_back y)%I
      with "Hfn Hmake Hnew [Hservices Hperm] Hdrop [$Hq $Hcell] Hw").
    iIntros (p x mid Hstart) "Hb [Hq Hcell] Hw".
    iDestruct ("Hperm" $! p x mid with "[//] Hb") as "(%Hp & Hb & Hresources)".
    iPoseProof (wp_observed_fill_api_at original fill p q x y mid Hp Hcell Hobserver with
      "Hservices Hresources Hb Hq Hcell Hw") as "Hrun".
    iApply (run_wand with "Hrun"). by iIntros ([[]|err]) "$".
  Qed.

  Variable error : loc -> E -> iProp Σ.

  (* The two permission grants are linear. The second is needed only
     at a world reachable after the first failure. The client uses
     the same registered code and output cell for both calls. *)
  Definition observed_attempt y :=
    fallible_build model reclaim (λ x, step x y) TuplePayload [y].

  Local Notation on_failure original q y := (borrow q y ∗ writable original)%I.
  Local Notation on_success q y := (λ _ : O, borrow q y ∗ read_back y)%I.

  Theorem wp_retry_from_apis_at original client get make create new fill drop q y w dst :
    raw_arg cell (Some cell) -> raw_arg observer (Some observer) ->
    fntbl_entry client (impl_client_tuple_retry get make) -∗
    fntbl_entry make (impl_client_tuple_witness drop fill create) -∗
    fntbl_entry create (impl_client_tuple_new new) -∗
    create_spec model runtime building TuplePayload new -∗
    discard_vacant_spec reclaim runtime building TuplePayload drop -∗
    fill_services fill -∗ get_raised_spec runtime error get -∗
    success_test wp_if_precond owns (on_success q y) -∗
    observer_grant original y w -∗
    (∀ first mid, ⌜observed_attempt y w (Raised first) mid⌝ -∗ observer_grant original y mid) -∗
    saved_cell dst None -∗ borrow q y -∗ writable original -∗ runtime w None -∗
    WP call_three client q (val_of_loc cell) dst
      {{ saved_output runtime owns error (on_failure original q y) (on_success q y)
          (observed_attempt y) w dst }}.
  Proof.
    iIntros (Hcell Hobserver)
      "Hfn #Hmake #Hcreate #Hnew #Hdrop #Hservices Hget Htest Hfirst Hnext Hdst Hq Hcell Hw".
    iApply (wp_tuple_retry model reclaim (λ _ x, step x y) runtime owns error
      (on_failure original q y) (on_success q y) y with
      "Hfn Hdst [Hfirst Hq Hcell Hw] [Hnext] Hget Htest").
    - by iApply (wp_witness_from_apis_at original make create new fill drop q y w Hcell Hobserver
        with "Hmake Hcreate Hnew Hdrop Hservices Hfirst Hq Hcell Hw").
    - iIntros (first mid Hfail) "[Hq Hcell] Hw".
      iDestruct ("Hnext" $! first mid with "[//]") as "Hgrant".
      by iApply (wp_witness_from_apis_at original make create new fill drop q y mid Hcell Hobserver
        with "Hmake Hcreate Hnew Hdrop Hservices Hgrant Hq Hcell Hw").
  Qed.

  Definition wp_retry_from_apis := wp_retry_from_apis_at None.
  Definition permissions := permissions_at None.
  Definition wp_observed_fill_api := wp_observed_fill_api_at None.
  Definition wp_witness_from_apis := wp_witness_from_apis_at None.
End Client.
