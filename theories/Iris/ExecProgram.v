From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects CacheProgram CacheBuilder
  NamespaceProgram MetadataLedger ModuleMetadata ExecProgram.
From SnakeEyes.Iris Require Import Contract Loan LoanFrame WorldLoan ScalarLoan ResultLoan
  Ownership CountedTransition RegisteredReply RegisteredStorage RegisteredField
  RegisteredResult RegisteredCall RegisteredError NamespaceProgram ModuleRunner
  PrivateReply StorageRead Realization ModuleMetadata.

Section Execution.
  Context {S : Type} `{Countable Id}.
  Variable c : callbacks S Id.
  Variable table : Id.
  Variable pool : object_heap Id.
  Local Notation init := (setup c).
  Local Notation b := (NamespaceProgram.cache init).
  Local Notation p := (CacheBuilder.callbacks b).
  Local Notation engine := (ExecProgram.engine c).
  Local Notation m := (public c).
  Local Notation q := (ExecProgram.counted c).
  Local Notation get := (λ _ : unit,ExecProgram.bootstrap c).
  Local Notation fix_call := (ExecProgram.fixup c).

  Record supported := {
    prepared : NamespaceProgram.supported init table pool;
    pinned : live pool table;
    file_live : ∀ s co,live pool co -> live pool (file c s co);
    resolves : RegisteredReply.ready pool Some get;
    fixes : RegisteredReply.ready pool Some fix_call;
    evaluates : RegisteredReply.ready pool Some (eval c);
    reports : RegisteredError.ready pool (absent c)
  }.

  Lemma runner_ok : supported -> ModuleRunner.supported engine pool.
  Proof.
    intros Hsafe.
    pose proof (NamespaceProgram.builder_ok init table pool (prepared Hsafe)) as Hbuilder.
    destruct Hbuilder as (Hm & Hquery & _).
    split; first (split; [intros s;rewrite (Hm s);exact (pinned Hsafe)|exact Hquery]).
    split; first exact (NamespaceProgram.removal_ok init table pool (prepared Hsafe)).
    split; [apply (evaluates Hsafe)|apply (reports Hsafe)].
  Qed.

  Lemma initialized : supported -> initializes b.
  Proof. intros Hsafe. exact (NamespaceProgram.initialized init table pool (prepared Hsafe)). Qed.

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation hold := (root γ).
  Local Notation path := (RegisteredField.borrow pool).
  Local Notation current := (registered γ pool η).
  Local Notation pin := (hold table).
  Local Notation outer := (reserved pin current).
  Local Notation caller := (ModuleMetadata.input hold).
  Local Notation reader := (together caller hold).
  Local Notation fields := (metadata hold path).
  Local Notation args := (kept pin caller).
  Local Notation store := (CountedTransition.counted γ pool η).
  Local Notation state := (private_roots γ pool η).
  Local Notation plain := (ModuleMetadata.execute m).
  Local Notation observed := (ModuleMetadata.execute q).
  Local Notation result := (returned γ pool η).

  Definition services := Entries (NamespaceProgram.entry init table pool γ η)
    (snapshot outer (select q)) (answer γ pool η Some get)
    (answer γ pool η Some fix_call) (ModuleRunner.entry engine pool γ η)
    (RegisteredStorage.drop p γ pool η).
  Definition entry := ModuleMetadata.entry services.

  (* An explicit path is backed by its caller root. Otherwise the
     pre-resolution world's code object supplies the projected path.
     Both cases preserve the source of the loan until fixup returns. *)
  Lemma select_ok :
    supported -> ⊢ selection outer reader fields (select q) (arguments services).
  Proof.
    intros Hsafe. apply snapshot_ok.
    iIntros ([[[[n co] source] cached] d] [s rs])
      "[[[[Hn Hco] Hsrc] Hcached] Hd] Hw".
    destruct source as [src|].
    - iAssert (⌜live pool src⌝)%I as %Hlive.
      { iDestruct "Hw" as "[_ [Hs _]]". iApply (root_live with "Hs Hsrc"). }
      iFrame "Hw". iSplitL "Hd Hn Hcached".
      + iFrame. done.
      + iIntros "[[[Hd Hn] _] Hcached]". by iFrame.
    - iAssert (⌜live pool co⌝)%I as %Hco.
      { iDestruct "Hw" as "[_ [Hs _]]". iApply (root_live with "Hs Hco"). }
      iFrame "Hw". iSplitL "Hd Hn Hcached".
      + iFrame. iPureIntro. exact (file_live Hsafe s co Hco).
      + iIntros "[[[Hd Hn] _] Hcached]". by iFrame.
  Qed.

  Theorem implement_pinned :
    supported -> ⊢ loan_operation outer caller hold observed entry.
  Proof.
    intros Hsafe. iApply (ModuleMetadata.implement q outer hold path services).
    iSplit.
    { iApply (NamespaceProgram.implement_pinned init table pool γ η (prepared Hsafe)). }
    iSplit; first iApply (select_ok Hsafe).
    iSplit.
    { iApply (reserve_loan pin current scalar hold (λ _ : unit,external q) (bootstrap services)).
      iApply (implement_reply γ pool η Some get scalar (resolves Hsafe)). }
    iSplit.
    { iApply (reserve_loan pin current (together fields hold) hold (ModuleMetadata.fixup q)
        (call_fixup services)).
      iApply (implement_reply γ pool η Some fix_call (together fields hold) (fixes Hsafe)). }
    iSplit.
    - iApply (reserve_loan pin current (frame_args hold) hold (evaluate q) (run_code services)).
      iApply (ModuleRunner.implement engine pool γ η (runner_ok Hsafe)).
    - iApply (reserve_drop pin current hold (release q) (ModuleMetadata.drop services)).
      iApply (drop_ok p γ pool η).
  Qed.

  Theorem implement : supported -> ⊢ loan_operation current args hold observed entry.
  Proof. intros Hsafe. rewrite loan_frame. exact (implement_pinned Hsafe). Qed.

  Lemma realize : realizable entry.
  Proof.
    apply ModuleMetadata.realize. repeat apply conj.
    - apply NamespaceProgram.realize.
    - apply realize_storage_read.
    - apply realize_answer.
    - apply realize_answer.
    - apply ModuleRunner.realize.
    - apply realize_counted.
  Qed.

  Local Notation account Hsafe := (λ a,track_execute m q (linked c (initialized Hsafe)) a).

  Lemma hidden : supported -> ⊢ loan_operation state args hold plain entry.
  Proof.
    intros Hsafe. iApply (hide γ pool η args plain observed entry (account Hsafe)).
    iApply (implement Hsafe).
  Qed.

  Theorem execute a s rs out t :
    supported -> ExecProgram.run c a s = (out,t) ->
    args a -∗ store s rs None ==∗ args a ∗ result rs out t.
  Proof.
    iIntros (Hsafe Hrun) "Ha Hw".
    iApply (RegisteredCall.execute γ pool η args plain observed entry (account Hsafe)
      a (ExecProgram.run c a) s rs out t realize (run_ok c a (initialized Hsafe)
        (NamespaceProgram.survives init table pool (prepared Hsafe))) Hrun with "[] Ha Hw").
    iApply (implement Hsafe).
  Qed.

  Corollary close_result a s rs out t :
    supported -> ExecProgram.run c a s = (out,t) ->
    args a -∗ store s rs None ==∗ args a ∗ store (close p out t) rs (pending out).
  Proof.
    iIntros (Hsafe Hrun) "Ha Hw".
    iMod (execute a s rs out t Hsafe Hrun with "Ha Hw") as "[$ H]".
    iApply (release_root p γ pool η rs out t with "H").
  Qed.
End Execution.
