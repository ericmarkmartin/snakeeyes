From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Objects CacheProgram CacheBuilder
  NamespaceProgram ExecProgram CompilerProgram PathProgram ModulePublish PublishProgram.
From SnakeEyes.Iris Require Import Contract Loan LoanFrame ResultLoan Ownership
  CountedTransition RegisteredReply RegisteredDrop RegisteredResult RegisteredCall
  PrivateReply Realization NamespaceProgram ExecProgram CompilerProgram ByteProgram ModulePublish.

Section Program.
  Context {S T : Type} `{Countable Id}.
  Variable compiler : CompilerProgram.callbacks S Id T.
  Variable executor : PathProgram.callbacks S Id.
  Variable table : Id.
  Variable pool : object_heap Id.
  Local Notation obj := (PathProgram.objects executor).
  Local Notation init := (setup obj).
  Local Notation b := (NamespaceProgram.cache init).
  Local Notation drop := (CompilerProgram.release compiler).
  Local Notation p := (PublishProgram.public compiler executor).
  Local Notation q := (PublishProgram.counted compiler executor).

  Definition supported := CompilerProgram.supported compiler pool ∧
    ByteProgram.supported executor table pool.

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation hold := (root γ).
  Local Notation pin := (hold table).
  Local Notation current := (registered γ pool η).
  Local Notation outer := (reserved pin current).
  Local Notation store := (CountedTransition.counted γ pool η).
  Local Notation result := (returned γ pool η).
  Local Notation make := (CompilerProgram.entry compiler pool γ η).
  Local Notation invoke := (ByteProgram.entry executor table pool γ η).
  Local Notation release_code := (RegisteredDrop.entry γ pool η Some drop).

  Definition entry := ModulePublish.entry make invoke release_code.

  Lemma realize : realizable entry.
  Proof.
    apply ModulePublish.realize; [apply CompilerProgram.realize|apply ByteProgram.realize|
      apply RegisteredDrop.realize].
  Qed.

  Variable bytes : text -> iProp Σ.
  Local Notation pair := (together bytes bytes).
  Local Notation args := (kept pin pair).
  Local Notation plain := (ModulePublish.publish p).
  Local Notation observed := (ModulePublish.publish q).

  Theorem implement_pinned : supported -> ⊢ loan_operation outer pair hold observed entry.
  Proof.
    intros [Hc He].
    iApply (ModulePublish.implement q outer bytes hold make invoke release_code).
    - iApply (reserve_loan pin current pair hold (ModulePublish.make q) make).
      iApply (CompilerProgram.implement compiler pool γ η bytes Hc).
    - iApply (ByteProgram.implement_pinned executor table pool γ η bytes He).
    - iApply (reserve_drop pin current hold (ModulePublish.release_code q) release_code).
      iApply (RegisteredDrop.implement γ pool η Some drop).
  Qed.

  Theorem implement : supported -> ⊢ loan_operation current args hold observed entry.
  Proof. intros Hsafe. rewrite loan_frame. exact (implement_pinned Hsafe). Qed.

  Local Notation account Hs := (λ a,PublishProgram.linked compiler executor a
    (ExecProgram.initialized obj table pool (objects_ok _ _ _ Hs)) (names_valid _ _ _ Hs)).

  Theorem hidden : supported ->
    ⊢ loan_operation (private_roots γ pool η) args hold plain entry.
  Proof.
    intros Hsafe. iApply (hide γ pool η args plain observed entry (account (proj2 Hsafe))).
    iApply (implement Hsafe).
  Qed.

  Theorem execute a s rs out t :
    supported -> PublishProgram.run compiler executor a s = (out,t) ->
    args a -∗ store s rs None ==∗ args a ∗ result rs out t.
  Proof.
    iIntros (Hsafe Hrun) "Ha Hw".
    have Hs := objects_ok _ _ _ (proj2 Hsafe).
    iApply (RegisteredCall.execute γ pool η args plain observed entry (account (proj2 Hsafe))
      a (PublishProgram.run compiler executor a) s rs out t realize
      (PublishProgram.run_ok compiler executor a (ExecProgram.initialized obj table pool Hs)
        (NamespaceProgram.survives init table pool (prepared _ _ _ Hs))) Hrun with "[] Ha Hw").
    iApply (implement Hsafe).
  Qed.

  Corollary close_result a s rs out t :
    supported -> PublishProgram.run compiler executor a s = (out,t) ->
    args a -∗ store s rs None ==∗ args a ∗ store
      (close (CacheBuilder.callbacks b) out t) rs (pending out).
  Proof.
    iIntros (Hsafe Hrun) "Ha Hw".
    iMod (execute a s rs out t Hsafe Hrun with "Ha Hw") as "[$ H]".
    iApply (release_root (CacheBuilder.callbacks b) γ pool η rs out t with "H").
  Qed.
End Program.
