From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Indexed Array Reference.
From SnakeEyes.CPython Require Import ReferenceCounts ReservePool IndexReadApi ListRuntime
  TupleReadLoans TupleReadApi.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.Examples.Indexed Require Import Code.

Local Open Scope Z_scope.

Section Clients.
  Context `{!refinedcG Σ}.

  (* A single nested call lets a known hit omit the error-service code,
     even when that service is needed for general indexed reads. *)
  Lemma wp_tuple_ref_once client get retain p iv n (Φ : val -> iProp Σ) :
    val_to_Z iv ssize_t = Some n ->
    fntbl_entry client (impl_client_tuple_ref get retain) -∗
    WP call_index get p iv {{ v, WP Call (Val retain) [Val v] {{ Φ }} }} -∗
    WP call_index client p iv {{ Φ }}.
  Proof.
    iIntros (Hi) "Hfn H".
    iApply (wp_indexed ssize_t _ _ _ n with "Hfn"); first done.
    iIntros (a b blocks Ha Hb) "Ha Hb".
    rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
    iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
    iApply (wp_wand with "H"). iIntros (ptr) "H".
    iApply (wp_wand with "H"). iIntros (v) "Hv". iApply wps_return.
    iFrame "Ha Hv". iExists iv. iFrame. iPureIntro. split; [exact (val_to_Z_length _ _ _ Hi)|done].
  Qed.
End Clients.

Section Reads.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Variable effects : sequence_effects Id loc.
  Variable q : Qp.
  Variable h : sequence_header Id.
  Variable ys : list Id.
  Variable flags : Z.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation reader := (tuple_reader γ η ptr resident q h ys flags).
  Local Notation arrays := (storage_arrays effects).
  Local Notation alive := (λ w, live (sequence_heap w)).
  Local Notation address := (λ (_ : sequence_world Id) x, ptr x).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation errors := (read_errors arrays runtime TuplePayload).
  Local Notation post :=
    (array_read_post arrays runtime reader owned alive address TupleBorrow).

  Theorem wp_client_tuple_get_at env client api p iv x w i :
    val_to_Z iv ssize_t = Some i ->
    fntbl_entry client (impl_client_tuple_get api) -∗
    read_entries TupleBorrow env api -∗ (⌜at_index ys i = None⌝ -∗ errors env) -∗
    reader p x -∗ runtime w None -∗
    WP call_index client p iv {{ post p ys x w i }}.
  Proof.
    iIntros (Hi) "Hclient Hcode Herr Hp Hw".
    iApply (wp_forward_index _ _ _ _ _ _ Hi with "Hclient").
    by iApply (wp_tuple_at token γ η ptr outside resident reserve effects q h ys flags
      env api p iv x w i Hi with "Hcode Herr Hp Hw").
  Qed.

  Theorem wp_client_tuple_ref_at env client get retain p iv x w i :
    val_to_Z iv ssize_t = Some i ->
    fntbl_entry client (impl_client_tuple_ref get retain) -∗
    read_entries TupleBorrow env get -∗ tuple_promotion retain -∗
    (⌜at_index ys i = None⌝ -∗ errors env) -∗ reader p x -∗ runtime w None -∗
    WP call_index client p iv {{ v, reader p x ∗
      object_post runtime owned (array_read arrays ys w i) v }}.
  Proof.
    iIntros (Hi) "Hclient Hcode Hpromote Herr Hp Hw".
    iApply (wp_tuple_ref_once _ _ _ _ _ _ _ Hi with "Hclient").
    iPoseProof (wp_tuple_at token γ η ptr outside resident reserve effects q h ys flags
      env get p iv x w i Hi with "Hcode Herr Hp Hw") as "Hread".
    iPoseProof (wp_tuple_promotion token γ η ptr outside resident reserve retain
      with "Hpromote") as "#Hretain".
    iApply (wp_wand with "Hread"). iIntros (u) "[Hp Hresult]".
    iDestruct "Hresult" as (out after Hread) "Hresult".
    destruct out as [y|err]; iDestruct "Hresult" as "(%Hborrow & _ & Hw)".
    - iPoseProof ("Hretain" $! u (Some y) after None Hborrow with "Hw") as "Hrun".
      iApply (wp_wand with "Hrun"). iIntros (v) "[_ Hresult]".
      iFrame "Hp". iExists (Returned y), after. by iFrame.
    - iPoseProof ("Hretain" $! u None after (Some err) Hborrow with "Hw") as "Hrun".
      iApply (wp_wand with "Hrun"). iIntros (v) "[_ Hresult]".
      iFrame "Hp". iExists (Raised err), after. by iFrame.
  Qed.

  Theorem wp_client_tuple_ref_hit env client get retain p iv x w i y :
    val_to_Z iv ssize_t = Some i -> at_index ys i = Some y ->
    fntbl_entry client (impl_client_tuple_ref get retain) -∗
    read_entries TupleBorrow env get -∗ tuple_promotion retain -∗
    reader p x -∗ runtime w None -∗
    WP call_index client p iv {{ v, reader p x ∗
      ⌜val_to_loc v = Some (ptr y) ∧ (ptr y).2 ≠ 0⌝ ∗ root γ y ∗ runtime w None }}.
  Proof.
    iIntros (Hi Hhit) "Hclient Hcode Hpromote Hp Hw".
    iPoseProof (wp_client_tuple_ref_at env client get retain p iv x w i Hi
      with "Hclient Hcode Hpromote [] Hp Hw") as "Hrun".
    { iIntros (Hmiss). congruence. }
    iApply (wp_wand with "Hrun"). iIntros (v) "[$ Hresult]".
    iDestruct "Hresult" as (out after Hread) "Hresult".
    destruct Hread as [z Hz|]; last congruence.
    have -> : z = y by congruence.
    iDestruct "Hresult" as "[(%u & %Hv & -> & Hroot) Hw]". by iFrame.
  Qed.
End Reads.
