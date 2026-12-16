From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Text CompilerStages CompilerProgram
  PathProgram ModulePublish PublishProgram.
From SnakeEyes.Iris Require Import Contract Reference ObjectCall Publication OperatorPhase Loan
  LoanFrame ScalarLoan ProductDrop Realization RealizeEffects RealizePublication PresentHandle
  PairExport Temporary LogicalTemporary Ownership RegisteredReply RegisteredDrop CompilerProgram
  ImportExecution ByteBinding ByteProgram PublishBinding PublishProgram.

(* Connect the actual service boundary. The compiler publishes an
   option handle. Import borrows its present object and releases its
   loans before the temporary is consumed. The interpreter table is
   pinned throughout the three services. *)
Section Services.
  Context {S T : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable c : CompilerProgram.callbacks S Id T.
  Variable e : PathProgram.callbacks S Id.
  Variable table : Id.
  Variable pool : object_heap Id.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation hold := (root γ).
  Local Notation current := (registered γ pool η).
  Local Notation pin := (hold table).
  Local Notation q := (PublishProgram.counted c e).
  Local Notation make := (CompilerProgram.entry c pool γ η).
  Local Notation use := (ByteProgram.entry e table pool γ η).
  Local Notation release := (RegisteredDrop.entry γ pool η Some (CompilerProgram.release c)).
  Local Notation bytes := (PresentHandle.matches (Σ:=Σ) (A:=text)).
  Local Notation optional := (logical_handle (accepted_ref (scalar (Σ:=Σ) (A:=text)))).
  Local Notation ref := (logical_handle hold).
  Local Notation denotes := (@eq (option Id)).
  Local Notation value := (option text).

  Definition runtime := reserved pin current.
  Definition read := PresentHandle.read (A:=text) runtime.
  Definition compile := PairExport.call make read read publish_logical.
  Definition execute := ByteBinding.binding_for read (identity_binding (A:=Id))
    (identity_binding (A:=value)) use publish_logical.
  Definition drop := opt release.
  Definition entry := LogicalTemporary.entry compile execute drop
    (λ a co,(a.2,co,None,None)).

  Lemma compile_ok :
    CompilerProgram.supported c pool ->
    ⊢ unary_spec runtime (pair_resources bytes bytes) (ModulePublish.make q)
      (owned_binding denotes ref compile).
  Proof.
    intros Hc.
    iApply (PairExport.implement runtime hold (ModulePublish.make q) make bytes bytes scalar
      scalar denotes ref read read publish_logical).
    - iApply PresentHandle.scalar_ok.
    - iApply PresentHandle.scalar_ok.
    - iApply logical_publication.
    - iApply (reserve_loan pin current (pair_loan scalar scalar) hold (ModulePublish.make q) make).
      iApply (CompilerProgram.implement c pool γ η scalar Hc).
  Qed.

  Lemma execute_ok :
    ByteProgram.supported e table pool ->
    ⊢ ByteBinding.spec (module_ops q) (λ _ _,True%type) runtime ref bytes optional NoPaths
      (owned_binding denotes ref execute).
  Proof.
    intros He. iApply (ByteBinding.implement (module_ops q) (λ _ _,True%type) runtime ref bytes
      optional NoPaths scalar hold denotes ref read identity_binding identity_binding use
      publish_logical).
    - iApply PresentHandle.scalar_ok.
    - iApply logical_loan.
    - iApply logical_loan.
    - iApply (ByteProgram.implement_pinned e table pool γ η scalar He).
    - iApply logical_publication.
  Qed.

  Lemma drop_ok : ⊢ release_spec runtime denotes ref (release_code q) drop.
  Proof.
    iApply (LogicalTemporary.release runtime hold (release_code q) release).
    iApply (reserve_drop pin current hold (release_code q) release).
    iApply (RegisteredDrop.implement γ pool η Some (CompilerProgram.release c)).
  Qed.

  Theorem implement :
    supported c e table pool ->
    ⊢ unary_spec runtime (pair_resources bytes bytes) (ModulePublish.publish q)
      (owned_binding denotes ref entry).
  Proof.
    intros [Hc He]. rewrite owned_call_equiv.
    iIntros "!>" ([h k] [raw key] w) "[Hs Hk] Hw".
    iApply (LogicalTemporary.start compile execute drop
      (λ a co,(a.2,co,None,None)) (h,k)).
    iApply (PublishBinding.run_publish q (λ _ _,True%type) runtime ref ref bytes optional
      denotes scalar compile execute drop h k None raw key w _ (λ _ _ _ _ _,I)
      with "[] [] [] [] [] [] Hs Hk Hw []").
    - iApply (compile_ok Hc).
    - iApply (execute_ok He).
    - iApply drop_ok.
    - iApply LogicalTemporary.loan.
    - done.
    - done.
    - iIntros (v) "Hs Hk Hv". by iFrame.
  Qed.

  Theorem realize : realizable entry.
  Proof.
    apply LogicalTemporary.realize.
    - apply realize_loan.
      + apply realize_pair; apply PresentHandle.realize.
      + apply realize_publication; [apply CompilerProgram.realize|apply RealizePublication.realize_logical].
    - apply realize_loan.
      + apply realize_pair; last apply realize_identity.
        apply realize_pair; last apply realize_identity.
        apply realize_pair; [apply PresentHandle.realize|apply realize_identity].
      + apply realize_publication; [apply ByteProgram.realize|apply RealizePublication.realize_logical].
    - apply realize_opt,RegisteredDrop.realize.
  Qed.
End Services.
