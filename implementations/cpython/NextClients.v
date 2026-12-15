From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Protocol Iteration.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Unary Reference Exception Iteration.
From SnakeEyes.Examples.Iteration Require Import Code Proof.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCode Release ReleaseCounts
  ExceptionCode Raised Clear ThreadCounts NextError Next NextHelpers NextCounts GivenStop.

Section Clients.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id}.
  Context {E : Type}.
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable instance : E -> Id.
  Local Notation heap := (object_heap Id).
  Local Notation receiver := (counted_receiver γ ptr).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation exception_type := (exception_address ptr instance).

  Variable methods : heap -> Id -> option addr.
  Variable stub : addr.
  Variable capabilities : heap -> Id -> capability -> bool.
  Variable env : next_symbols.
  Variable lib : support_symbols.
  Variable rest : heap -> iProp Σ.
  Variable advance : Id -> heap -> api_result (option Id) E -> heap -> Prop.
  Variable is_stop : E -> bool.
  Variable finalize : Id -> option E -> heap -> heap -> Prop.

  Local Notation runtime := (next_runtime γ ptr outside instance methods env lib rest).
  Local Notation state := (thread_rest γ ptr instance (support_tls lib) (next_state env)
    (slots_rest ptr methods env rest)).
  Local Notation caps := (next_capabilities methods stub capabilities).
  Local Notation slot := (next_address methods stub).
  Local Notation release := (released outside finalize).
  Local Notation replace := (λ err e, release (instance e) err).
  Local Notation release_stop := (λ e, release (instance e) None).
  Local Notation xdec := (restore_xdecref (support_deps lib)).
  Local Notation dec := (restore_decref (support_deps lib)).

  (* Both the iterator's StopIteration cleanup and the client's decref
     operate on the same physical counts and use the same deallocator. *)
  Definition next_releases dealloc check : iProp Σ :=
    (fntbl_entry xdec (impl_Py_XDECREF dec) ∗
     fntbl_entry dec (impl_Py_DECREF dealloc check) ∗
     fntbl_entry check impl_snakeeyes_immortal_bit ∗
     deallocate_last γ ptr outside state finalize dealloc)%I.

  Lemma wp_counted_PyIter_Next api dealloc check :
    fntbl_entry api (next_body env) -∗ next_entries env lib -∗
    next_releases dealloc check -∗
    next_callback runtime receiver owned caps slot advance -∗
    given_stop runtime exception_type is_stop env lib -∗
    next_spec runtime receiver owned caps advance is_stop release_stop api.
  Proof.
    iIntros "#Hapi #Hentries (#Hx & #Hd & #Hcheck & #Hfree) #Hslot #Hgiven".
    iPoseProof (counted_release γ ptr outside state finalize dealloc with "Hfree") as "#Hcounts".
    iPoseProof (wp_Py_XDECREF with "Hx Hd Hcheck Hcounts") as "#Hxdec".
    iPoseProof (decref_for_instances _ _ _ instance with "Hxdec") as "#Hdrop".
    iPoseProof (counted_next_access γ ptr outside instance methods env lib rest) as "#Haccess".
    iPoseProof (wp_next_errors _ _ _ _ replace env lib with "Hentries Haccess Hgiven Hdrop")
      as "#Herrors".
    iDestruct "Hentries" as "[#Htype _]".
    iApply (wp_PyIter_Next with "Hapi Htype [] Hslot Herrors").
    iApply counted_next_fields.
  Qed.

  Lemma wp_linked_next_client client api dealloc check p x h :
    supports CheckIterator (caps h x) = true ->
    fntbl_entry client (impl_client_next api) -∗
    fntbl_entry api (next_body env) -∗ next_entries env lib -∗ next_releases dealloc check -∗
    next_callback runtime receiver owned caps slot advance -∗
    given_stop runtime exception_type is_stop env lib -∗
    receiver p x -∗ runtime h None -∗
    WP call_ptr client p {{ next_post runtime receiver owned advance is_stop release_stop p x h }}.
  Proof.
    iIntros (Hiter) "Hclient Hapi Hentries Hrelease Hslot Hgiven Hp Hw".
    iPoseProof (wp_counted_PyIter_Next with "Hapi Hentries Hrelease Hslot Hgiven") as "#Hnext".
    by iApply (wp_next_client with "Hclient Hnext Hp Hw").
  Qed.

  Lemma wp_linked_skip_error client occurred next api dealloc check p x h :
    supports CheckIterator (caps h x) = true ->
    fntbl_entry client (impl_client_skip_error occurred next api) -∗
    fntbl_entry next (next_body env) -∗
    fntbl_entry occurred (impl_PyErr_Occurred (next_occurred env) (next_get env)) -∗
    fntbl_entry api (impl_Py_DecRef xdec) -∗
    next_entries env lib -∗ next_releases dealloc check -∗
    next_callback runtime receiver owned caps slot advance -∗
    given_stop runtime exception_type is_stop env lib -∗
    receiver p x -∗ runtime h None -∗
    WP call_ptr client p {{ v, receiver p x ∗ ∃ item err mid after,
      ⌜next_call advance is_stop release_stop x h item err mid⌝ ∗
      ⌜drop_effect release item err mid after⌝ ∗
      ⌜indicator_value exception_type after err v⌝ ∗ runtime after err }}.
  Proof.
    iIntros (Hiter) "Hclient Hnext Hoccurred Hapi #Hentries #Hrelease Hslot Hgiven Hp Hw".
    iPoseProof (wp_counted_PyIter_Next with "Hnext Hentries Hrelease Hslot Hgiven") as "#Hiter".
    iPoseProof (counted_next_access γ ptr outside instance methods env lib rest) as "#Haccess".
    iPoseProof (wp_next_indicator with "Hoccurred Hentries Haccess") as "#Hread".
    iDestruct "Hrelease" as "(#Hx & #Hd & #Htest & #Hfree)".
    iPoseProof (wp_counted_release γ ptr outside state finalize _ _ _ _ _
      with "Hapi Hx Hd Htest Hfree") as "#Hdec".
    by iApply (wp_skip_error with "Hclient Hiter Hdec Hread Hp Hw").
  Qed.

  (* Instantiate the single StopIteration test with the actual
     PyErr_GivenExceptionMatches and PyType_IsSubtype implementations. *)
  Corollary wp_skip_error_with_matching test sub client occurred next api dealloc check p x h :
    supports CheckIterator (caps h x) = true ->
    fntbl_entry client (impl_client_skip_error occurred next api) -∗
    fntbl_entry next (next_body env) -∗
    fntbl_entry occurred (impl_PyErr_Occurred (next_occurred env) (next_get env)) -∗
    fntbl_entry api (impl_Py_DecRef xdec) -∗
    next_entries env lib -∗ next_releases dealloc check -∗
    next_callback runtime receiver owned caps slot advance -∗
    stop_entries lib test sub -∗ stop_fields runtime exception_type is_stop env sub -∗
    receiver p x -∗ runtime h None -∗
    WP call_ptr client p {{ v, receiver p x ∗ ∃ item err mid after,
      ⌜next_call advance is_stop release_stop x h item err mid⌝ ∗
      ⌜drop_effect release item err mid after⌝ ∗
      ⌜indicator_value exception_type after err v⌝ ∗ runtime after err }}.
  Proof.
    iIntros (Hiter) "Hclient Hnext Hoccurred Hapi Hentries Hrelease Hslot Htest Hfields Hp Hw".
    iPoseProof (wp_given_stop with "Htest Hfields") as "#Hgiven".
    by iApply (wp_linked_skip_error with
      "Hclient Hnext Hoccurred Hapi Hentries Hrelease Hslot Hgiven Hp Hw").
  Qed.
End Clients.
