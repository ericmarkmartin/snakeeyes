From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Length Truth.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.CAPI Require Import Unary Truth.
From SnakeEyes.CPython Require Import Fields SizeDispatch TruthCode TruthOps TruthDispatch Truth.
From SnakeEyes.Examples.Length Require Import PairedDispatch PairedTruth.

Local Open Scope string_scope.

(* Own one receiver header, three type-table fields and the method
   pointer in each non-null table. Each probe borrows the same header.
   All fields are returned before the selected method is invoked. *)
Section Fields.
  Context `{!refinedcG Σ}.
  Variable env : truth_symbols.
  Variable p t : loc.
  Variable tables : table_kind -> loc.
  Variable targets : table_kind -> option addr.

  Definition truth_members k : iProp Σ :=
    (ptr_field t struct__typeobject (suite_member k) (tables k) ∗
      nullable_method (tables k) (suite_layout k) (slot_member k) (targets k))%I.

  Definition singleton_headers : iProp Σ :=
    (∃ a b c, object_type (true_object env) a ∗ object_type (false_object env) b ∗
      object_type (none_object env) c)%I.

  Definition truth_fields : iProp Σ :=
    (object_type p t ∗ truth_members BooleanTable ∗ truth_members MappingTable ∗
      truth_members SequenceTable ∗ singleton_headers)%I.

  Lemma readable_object q t' :
    object_type q t' -∗ loc_in_bounds q 0 ∗ alloc_alive_loc q.
  Proof.
    iIntros "H". iSplit; first by iApply field_bounds.
    iDestruct "H" as "(_ & _ & Hcell)". iDestruct "Hcell" as (share) "Hcell".
    iApply (alloc_alive_loc_mono (q at{struct__object}ₗ "ob_type")); first done.
    iApply (heap_mapsto_alive with "Hcell"). by rewrite val_of_loc_n_length.
  Qed.

  Lemma fields_valid R :
    ⊢ valid_constants env p (truth_fields ∗ R).
  Proof.
    rewrite /valid_constants /valid_pointer.
    iSplit.
    { iIntros "!> [[Hp _] _]". by iApply (readable_object with "Hp"). }
    iSplit; [|iSplit]; iIntros "!> [(_ & _ & _ & _ & Hs) _]";
      iDestruct "Hs" as (a b c) "(Ha & Hb & Hc)".
    - by iApply (readable_object with "Ha").
    - by iApply (readable_object with "Hb").
    - by iApply (readable_object with "Hc").
  Qed.

  Lemma fields_tables R :
    ⊢ truth_tables p targets (truth_fields ∗ R).
  Proof.
    iIntros "!>" (k) "[(Hp & Hnum & Hmap & Hseq & Hs) HR]".
    iExists t, (tables k). rewrite /truth_view. destruct k.
    - iSplitL "Hp Hnum"; first by iFrame.
      iIntros "[Hp Hnum]". by iFrame.
    - iSplitL "Hp Hmap"; first by iFrame.
      iIntros "[Hp Hmap]". by iFrame.
    - iSplitL "Hp Hseq"; first by iFrame.
      iIntros "[Hp Hseq]". by iFrame.
  Qed.

  Definition other_truth_fields :=
    (truth_members BooleanTable ∗ truth_members MappingTable ∗ singleton_headers)%I.

  Lemma split_sequence_target fn :
    targets SequenceTable = Some fn ->
    truth_fields ⊣⊢
      route_view (ThroughSequence t (tables SequenceTable)) p fn ∗ other_truth_fields.
  Proof.
    intros Htarget. rewrite /truth_fields /other_truth_fields /truth_members Htarget.
    iSplit.
    - iIntros "(Hp & Hnb & Hmp & Hsq & Hs)". iFrame.
    - iIntros "([Hp Hsq] & Hnb & Hmp & Hs)". iFrame.
  Qed.

  Context {E : Type}.

  Lemma wp_truth_direct api R (Φ : api_result bool E -> iProp Σ) :
    fntbl_entry api (truth_body env) -∗ fntbl_entry (type_api env) impl_Py_TYPE -∗
    truth_fields -∗ R -∗
    (truth_fields -∗ R -∗ follow (truth_route_at env p targets) p Φ) -∗
    run (truth_binding IsTrue api) p Φ.
  Proof.
    iIntros "Hapi Htype Hfields HR Hcontinue".
    iPoseProof (fields_valid R) as "#Hvalid". iPoseProof (fields_tables R) as "#Htables".
    iApply (wp_truth_dispatch with "Hapi Htype Hvalid Htables [$Hfields $HR]").
    by iIntros "[Hfields HR]"; iApply ("Hcontinue" with "Hfields HR").
  Qed.

  (* This continuation also covers a direct call to PyObject_IsTrue
     within a longer generated function. *)
  Definition truth_relay op api client :=
    (∀ Φ : api_result bool E -> iProp Σ,
       run (truth_binding IsTrue api) p Φ -∗ run (truth_binding op client) p Φ)%I.

  Lemma relay_direct api : ⊢ truth_relay IsTrue api api.
  Proof. by iIntros (Φ) "H". Qed.

  Lemma relay_client op api entry client :
    truth_client_entry op client entry -∗ truth_export op api entry -∗
    truth_relay op api client.
  Proof.
    iIntros "Hclient Hentry" (Φ) "Htruth".
    destruct op.
    - iDestruct "Hentry" as %->. by iApply (wp_forward_ptr with "Hclient").
    - iApply (wp_forward_ptr with "Hclient"). by iApply (wp_PyObject_Not with "Hentry").
  Qed.

  Lemma wp_truth_fields op api entry client R (Φ : api_result bool E -> iProp Σ) :
    truth_client_entry op client entry -∗ truth_export op api entry -∗
    fntbl_entry api (truth_body env) -∗ fntbl_entry (type_api env) impl_Py_TYPE -∗
    truth_fields -∗ R -∗
    (truth_fields -∗ R -∗ follow (truth_route_at env p targets) p Φ) -∗
    run (truth_binding op client) p Φ.
  Proof.
    iIntros "Hclient Hentry Hapi Htype Hfields HR Hcontinue".
    iPoseProof (relay_client op api entry client with "Hclient Hentry") as "Hrelay".
    iApply "Hrelay". by iApply (wp_truth_direct api R Φ with "Hapi Htype Hfields HR Hcontinue").
  Qed.
End Fields.
