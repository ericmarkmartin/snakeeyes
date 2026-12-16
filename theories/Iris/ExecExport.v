From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects ImportExecution ModuleMetadata
  ExecProgram ExecAgreement.
From SnakeEyes.Iris Require Import Contract ObjectCall OperatorPhase Loan LoanFrame
  Ownership PrivateReply StorageRead Publication ModuleMetadata ImportExecution ExecBinding
  ExecProgram Realization RealizeEffects RealizePublication.

Section Export.
  Context {S : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable c : callbacks S Id.
  Variable table : Id.
  Variable pool : object_heap Id.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation hold := (root γ).
  Local Notation runner := (ExecProgram.entry c table pool γ η).
  Local Notation p := (ExecProgram.public c).

  Definition runtime := reserved (hold table) (private_roots γ pool η).

  Lemma hidden :
    supported c table pool ->
    ⊢ loan_operation runtime (input hold) hold (ModuleMetadata.execute p) runner.
  Proof.
    intros Hsafe. unfold runtime. rewrite -loan_frame.
    exact (ExecProgram.hidden c table pool γ η Hsafe).
  Qed.

  Section Handles.
    Context {Handle K V : Type}.
    Variable receiver : Handle -> Id -> iProp Σ.
    Variable optional : Handle -> option Id -> iProp Σ.
    Variable denotes : V -> option K -> Prop.
    Variable owns : K -> Id -> iProp Σ.
    Variable required : binding Σ Handle Id.
    Variable nullable : binding Σ Handle (option Id).
    Variable publish : binding Σ (api_result Id Id) V.

    Definition service := owned_binding (E:=Id) denotes owns
      (binding_for required nullable runner publish).

    Theorem implement valid :
      supported c table pool ->
      loan_spec runtime receiver hold required -∗
      loan_spec runtime optional (accepted_ref hold) nullable -∗
      publication_spec runtime hold denotes owns publish -∗
      spec p valid runtime receiver optional service.
    Proof.
      iIntros (Hsafe) "Hr Ho Hp".
      iApply (ExecBinding.implement p valid runtime receiver optional hold
        denotes owns required nullable runner publish with "Hr Ho [] Hp").
      iApply (hidden Hsafe).
    Qed.

    Theorem public {A P} (m : execution_model S A Id P Id) :
      stages c m -> supported c table pool ->
      loan_spec runtime receiver hold required -∗
      loan_spec runtime optional (accepted_ref hold) nullable -∗
      publication_spec runtime hold denotes owns publish -∗
      object_spec m runtime receiver optional service.
    Proof.
      iIntros (Hagree Hsafe) "Hr Ho Hp".
      iApply (ExecBinding.specialize p (suitable m) runtime receiver optional m service
        (ExecAgreement.compatible c m Hagree) (λ _ _ Hs,Hs)).
      by iApply (implement _ Hsafe with "Hr Ho Hp").
    Qed.

    Lemma realize :
      realizable required -> realizable nullable -> realizable publish -> realizable service.
    Proof.
      intros Hr Ho Hp. apply realize_owned,realize_loan.
      - apply realize_pair; last done. apply realize_pair; last done. by apply realize_pair.
      - apply realize_publication; [apply ExecProgram.realize|done].
    Qed.
  End Handles.

  (* Logical handles exercise the full four-handle decoder and
     publication path without committing to a physical pointer layout. *)
  Definition receiver (ptr : option Id) obj := (⌜ptr = Some obj⌝ ∗ hold obj)%I.
  Definition optional := logical_handle (accepted_ref hold).
  Definition required := storage_read runtime (λ _ (ptr : option Id),ptr).
  Definition logical := service (@eq (option Id)) (logical_handle hold) required
    identity_binding publish_logical.

  Lemma required_ok : ⊢ loan_spec runtime receiver hold required.
  Proof.
    iIntros "!>" (ptr obj w) "[-> Hobj] Hw".
    iApply (run_storage_read runtime (λ _ (ptr : option Id),ptr) w None (Some obj) obj _ eq_refl
      with "Hw").
    iIntros "Hw". iFrame. iSplit; first done. iIntros "Handle". by iFrame.
  Qed.

  Theorem logical_ok :
    supported c table pool ->
    ⊢ spec p (λ _ _,True%type) runtime receiver optional logical.
  Proof.
    intros Hsafe. iApply (implement receiver optional (@eq (option Id)) (logical_handle hold)
      required identity_binding publish_logical _ Hsafe).
    - iApply required_ok.
    - iApply logical_loan.
    - iApply logical_publication.
  Qed.

  Lemma realize_logical : realizable logical.
  Proof.
    apply realize; [apply realize_storage_read|apply realize_identity|
      apply RealizePublication.realize_logical].
  Qed.
End Export.
