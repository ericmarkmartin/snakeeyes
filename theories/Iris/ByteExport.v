From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Text ImportExecution
  PathProgram ByteExecution ByteProgram ByteAgreement.
From SnakeEyes.Iris Require Import Contract ObjectCall OperatorPhase Loan LoanFrame
  Ownership PrivateReply StorageRead Publication ScalarLoan ImportExecution ByteBinding
  ByteExecution ByteProgram Realization RealizePublication.
Require SnakeEyes.Iris.FourLoans SnakeEyes.Iris.ExecExport.

Section Export.
  Context {S : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable c : PathProgram.callbacks S Id.
  Variable table : Id.
  Variable pool : object_heap Id.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation hold := (root γ).
  Local Notation runner := (ByteProgram.entry c table pool γ η).
  Local Notation p := (ByteProgram.public c).
  Local Notation runtime := (ExecExport.runtime table pool γ η).

  Lemma hidden payload :
    supported c table pool ->
    ⊢ loan_operation runtime (input payload hold) hold (ByteExecution.execute p) runner.
  Proof.
    intros Hsafe. unfold ExecExport.runtime. rewrite -loan_frame.
    exact (ByteProgram.hidden c table pool γ η payload Hsafe).
  Qed.

  Section Handles.
    Context {Handle Str K V : Type}.
    Variable receiver : Handle -> Id -> iProp Σ.
    Variable bytes : Str -> text -> iProp Σ.
    Variable path : Str -> option text -> iProp Σ.
    Variable payload : text -> iProp Σ.
    Variable denotes : V -> option K -> Prop.
    Variable owns : K -> Id -> iProp Σ.
    Variable read : binding Σ Str text.
    Variable required : binding Σ Handle Id.
    Variable nullable : binding Σ Str (option text).
    Variable publish : binding Σ (api_result Id Id) V.

    Definition service := owned_binding (E:=Id) denotes owns
      (binding_for read required nullable runner publish).

    Theorem implement form valid :
      supported c table pool ->
      loan_spec runtime bytes payload read -∗
      loan_spec runtime receiver hold required -∗
      loan_spec runtime path (accepted_ref payload) nullable -∗
      publication_spec runtime hold denotes owns publish -∗
      spec p valid runtime receiver bytes path form service.
    Proof.
      iIntros (Hsafe) "Hn Hr Ho Hp".
      iApply (ByteBinding.implement p valid runtime receiver bytes path form payload hold
        denotes owns read required nullable runner publish with "Hn Hr Ho [] Hp").
      iApply (hidden payload Hsafe).
    Qed.

    Theorem public {A P} (m : execution_model S A Id P Id) form :
      stages c m -> supported c table pool ->
      loan_spec runtime bytes payload read -∗
      loan_spec runtime receiver hold required -∗
      loan_spec runtime path (accepted_ref payload) nullable -∗
      publication_spec runtime hold denotes owns publish -∗
      bytes_spec m runtime receiver bytes path form service.
    Proof.
      iIntros (Hagree Hsafe) "Hn Hr Ho Hp".
      iApply (ByteBinding.specialize p (suitable m) runtime receiver bytes path form m service
        (ByteAgreement.compatible c m Hagree) (λ _ _ Hs,Hs)).
      by iApply (implement _ _ Hsafe with "Hn Hr Ho Hp").
    Qed.

    Lemma realize :
      realizable read -> realizable required -> realizable nullable ->
      realizable publish -> realizable service.
    Proof.
      intros Hn Hr Ho Hp.
      exact (FourLoans.realize read required nullable nullable denotes owns runner publish
        Hn Hr Ho Ho (ByteProgram.realize c table pool γ η) Hp).
    Qed.
  End Handles.

  (* Strings may be represented by their contents in a logical
     binding. A required string handle must nevertheless be present. *)
  Definition name (ptr : option text) raw := (⌜ptr = Some raw⌝ : iProp Σ)%I.
  Definition optional := logical_handle (accepted_ref (scalar (Σ:=Σ) (A:=text))).
  Definition read_name := storage_read runtime (λ _ (ptr : option text),ptr).
  Local Notation required := (ExecExport.required table pool γ η).
  Definition logical := service (@eq (option Id)) (logical_handle hold) read_name required
    identity_binding publish_logical.

  Lemma read_ok : ⊢ loan_spec runtime name scalar read_name.
  Proof.
    iIntros "!>" (ptr raw w ->) "Hw".
    iApply (run_storage_read runtime (λ _ (ptr : option text),ptr) w None (Some raw) raw _ eq_refl
      with "Hw"). iIntros "Hw". iFrame. iSplit; first done. iFrame. by iIntros "_".
  Qed.

  Theorem logical_ok form :
    supported c table pool ->
    ⊢ spec p (λ _ _,True%type) runtime (ExecExport.receiver γ) name optional form logical.
  Proof.
    intros Hsafe. iApply (implement (ExecExport.receiver γ) name optional scalar
      (@eq (option Id)) (logical_handle hold) read_name required identity_binding
      publish_logical form _ Hsafe).
    - iApply read_ok.
    - iApply ExecExport.required_ok.
    - iApply logical_loan.
    - iApply logical_publication.
  Qed.

  Lemma realize_logical : realizable logical.
  Proof.
    apply realize; [apply realize_storage_read|apply realize_storage_read|apply realize_identity|
      apply RealizePublication.realize_logical].
  Qed.
End Export.
