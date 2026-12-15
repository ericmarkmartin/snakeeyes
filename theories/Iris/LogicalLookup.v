From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Lookup.
From SnakeEyes.Iris Require Import Contract Effects Loan ObjectCall Publication
  OptionalPublication StatusOutput Lookup FilteredLookup LookupPresence LookupExport
  Realization RealizeEffects RealizePublication RealizeLookup.

(* Publish logical handles and the same three-way optional status as the
   C API. The caller supplies two individual loans. These can denote the
   same object without sharing either token. *)
Section Logical.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable model : lookup_model W O E.
  Variable kind : lookup_kind.
  Variable runtime : W -> option E -> iProp Σ.
  Variable unicode : W -> O -> Prop.
  Variable hold : O -> iProp Σ.
  Local Notation args := (O * O)%type.
  Local Notation result := (api_result (option O) E).
  Local Notation receive := (logical_handle hold).
  Local Notation borrow := (pair_loan hold hold).
  Local Notation denotes := (@eq (option O)).
  Local Notation item := (λ out : result, (encode_result id None out).1).

  Definition inputs : binding Σ args args := pair_binding identity_binding identity_binding.

  Lemma pair_ok : ⊢ loan_spec runtime (pair_resources receive receive) borrow inputs.
  Proof.
    iApply (loan_pair runtime receive hold receive hold identity_binding identity_binding
      with "[] []"); iApply logical_loan.
  Qed.

  Lemma realize_inputs : realizable inputs.
  Proof. by apply realize_pair; apply realize_identity. Qed.

  Variable read : binding Σ args (api_result O E).
  Variable lookup : binding Σ args result.
  Variable drop : binding Σ O unit.
  Variable notify : binding Σ E unit.

  Definition raw_get := loan_binding inputs (publish_binding read publish_logical).
  Definition get_entry := owned_binding (E:=E) denotes receive raw_get.
  Definition raw_optional := loan_binding inputs (publish_binding lookup
    (status_publisher optional_status (optional_publisher None publish_logical))).
  Definition optional_entry := status_output denotes receive optional_status item raw_optional.
  Definition presence_entry policy :=
    loan_binding inputs (check_binding policy lookup drop notify).

  Lemma get_entry_ok :
    strong_get_spec model kind runtime unicode borrow hold read -∗
    get_spec model runtime receive unicode kind get_entry.
  Proof.
    iIntros "#Hread". iApply (export_get model kind runtime receive unicode borrow hold
      denotes receive inputs read publish_logical with "[] Hread []").
    - iApply pair_ok.
    - iApply logical_publication.
  Qed.

  Lemma optional_entry_ok :
    strong_lookup_spec model kind runtime unicode borrow hold lookup -∗
    optional_spec model runtime receive unicode kind optional_entry.
  Proof.
    iIntros "#Hread". iApply (export_optional model kind runtime receive unicode borrow hold
      denotes receive inputs lookup (optional_publisher None publish_logical) with "[] Hread []").
    - iApply pair_ok.
    - iApply (publish_optional runtime hold denotes receive None publish_logical eq_refl with "[]").
      iApply logical_publication.
  Qed.

  Lemma presence_entry_ok policy :
    strong_lookup_spec model kind runtime unicode borrow hold lookup -∗
    discard_spec model runtime hold drop -∗ report_spec model runtime policy notify -∗
    presence_spec model runtime receive unicode kind policy (presence_entry policy).
  Proof.
    iIntros "#Hread #Hdrop #Hnotify". iApply (implement_presence model kind runtime receive
      unicode borrow hold policy inputs lookup drop notify with "[] Hread Hdrop Hnotify").
    iApply pair_ok.
  Qed.

  Lemma realize_raw_get : realizable read -> realizable raw_get.
  Proof.
    intros Hread. apply realize_loan; first apply realize_inputs.
    apply realize_publication; [done|apply realize_logical].
  Qed.

  Lemma realize_get_entry : realizable read -> realizable get_entry.
  Proof. intros. apply realize_owned. by apply realize_raw_get. Qed.

  Lemma realize_raw_optional : realizable lookup -> realizable raw_optional.
  Proof.
    intros Hlookup. apply realize_loan; first apply realize_inputs.
    apply realize_publication; first done.
    apply realize_status_publisher, realize_optional, realize_logical.
  Qed.

  Lemma realize_optional_entry : realizable lookup -> realizable optional_entry.
  Proof. intros. apply realize_status_output. by apply realize_raw_optional. Qed.

  Lemma realize_presence_entry policy :
    realizable lookup -> realizable drop ->
    (policy = ReportUnraisable -> realizable notify) -> realizable (presence_entry policy).
  Proof.
    intros. apply realize_loan; first apply realize_inputs. by apply realize_presence.
  Qed.
End Logical.
