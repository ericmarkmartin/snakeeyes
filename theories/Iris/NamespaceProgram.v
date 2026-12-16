From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects CacheProgram CacheBuilder
  BuilderSuccess NamespaceLedger ModuleNamespace NamespaceProgram.
From SnakeEyes.Iris Require Import Contract Loan LoanFrame HandlerFrame ScalarLoan Ownership
  CountedTransition RegisteredReply RegisteredStorage RegisteredBuilder RegisteredField
  RegisteredRemoval RegisteredResult RegisteredCall PrivateReply StorageRead ModuleNamespace
  Realization.

Section Namespace.
  Context {S : Type} `{Countable Id}.
  Variable c : callbacks S Id.
  Variable table : Id.
  Variable pool : object_heap Id.
  Local Notation b := (cache c).
  Local Notation p := (CacheBuilder.callbacks b).
  Local Notation cleanup := (NamespaceProgram.cleanup c).
  Local Notation m := (public c).
  Local Notation q := (NamespaceProgram.counted c).

  Record supported := {
    builder_ok : RegisteredBuilder.supported b table pool;
    removal_ok : RegisteredRemoval.supported p cleanup pool;
    survives : keeps_module b;
    available : ∀ s obj d,module_dict b s obj = Some d -> live pool d;
    presence : ready pool (λ _,None) (test c);
    installation : ready pool (λ _,None) (NamespaceProgram.write c)
  }.

  Lemma initialized : supported -> initializes b.
  Proof. intros Hsafe. exact (proj1 (proj2 (proj2 (proj2 (builder_ok Hsafe))))). Qed.

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation hold := (root γ).
  Local Notation loan := (RegisteredField.borrow pool).
  Local Notation current := (registered γ pool η).
  Local Notation pin := (hold table).
  Local Notation outer := (reserved pin current).
  Local Notation input := (kept pin hold).
  Local Notation store := (CountedTransition.counted γ pool η).
  Local Notation state := (private_roots γ pool η).
  Local Notation plain := (ModuleNamespace.namespace m).
  Local Notation observed := (ModuleNamespace.namespace q).
  Local Notation result := (returned γ pool η).

  Definition services := Entries (strong b table pool γ η)
    (get outer (module_dict b))
    (answer γ pool η (λ _,None) (test c))
    (answer γ pool η (λ _,None) (NamespaceProgram.write c))
    (RegisteredField.copy pool γ η)
    (RegisteredRemoval.handler p cleanup pool γ η) (RegisteredStorage.drop p γ pool η).
  Definition entry := ModuleNamespace.entry services.

  Theorem implement_pinned :
    supported -> ⊢ loan_operation outer hold hold observed entry.
  Proof.
    intros Hsafe.
    iApply (ModuleNamespace.implement q outer hold loan services
      (readable_counted c (initialized Hsafe) (survives Hsafe))).
    iSplit; first iApply (implement_strong b table pool γ η (builder_ok Hsafe)).
    iSplit; first iApply (RegisteredField.read pool γ outer (module_dict b) (available Hsafe)).
    iSplit.
    { iApply (reserve_loan pin current loan scalar (has_builtins q) (contains services)).
      iApply (implement_reply γ pool η (λ _,None) (test c) loan (presence Hsafe)). }
    iSplit.
    { iApply (reserve_loan pin current loan scalar (install q) (ModuleNamespace.write services)).
      iApply (implement_reply γ pool η (λ _,None) (NamespaceProgram.write c)
        loan (installation Hsafe)). }
    iSplit.
    { iApply (reserve_loan pin current loan hold (retain q) (ModuleNamespace.copy services)).
      iApply (RegisteredField.promote pool γ η). }
    iSplit.
    - iApply (reserve_handler pin current hold (remove q) (handle_failure services)).
      iApply (RegisteredRemoval.implement p cleanup pool γ η (removal_ok Hsafe)).
    - iApply (reserve_drop pin current hold (release q) (ModuleNamespace.drop services)).
      iApply (drop_ok p γ pool η).
  Qed.

  Theorem implement : supported -> ⊢ loan_operation current input hold observed entry.
  Proof. intros Hsafe. rewrite loan_frame. exact (implement_pinned Hsafe). Qed.

  Lemma realize : realizable entry.
  Proof.
    apply ModuleNamespace.realize. repeat apply conj.
    - apply realize_strong.
    - apply realize_storage_read.
    - apply realize_answer.
    - apply realize_answer.
    - apply realize_answer.
    - apply RegisteredRemoval.realize.
    - apply realize_counted.
  Qed.

  Local Notation account Hsafe :=
    (λ a,track_namespace m q (linked c (initialized Hsafe)) a).

  Lemma hidden : supported -> ⊢ loan_operation state input hold plain entry.
  Proof.
    intros Hsafe. iApply (hide γ pool η input plain observed entry (account Hsafe)).
    iApply (implement Hsafe).
  Qed.

  Theorem execute name s rs out t :
    supported -> NamespaceProgram.run c name s = (out,t) ->
    input name -∗ store s rs None ==∗ input name ∗ result rs out t.
  Proof.
    iIntros (Hsafe Hrun) "Ha Hw".
    iApply (RegisteredCall.execute γ pool η input plain observed entry (account Hsafe)
      name (NamespaceProgram.run c name) s rs out t realize
      (run_ok c (initialized Hsafe) (survives Hsafe) name) Hrun with "[] Ha Hw").
    iApply (implement Hsafe).
  Qed.

  Corollary close_result name s rs out t :
    supported -> NamespaceProgram.run c name s = (out,t) ->
    input name -∗ store s rs None ==∗ input name ∗ store (close p out t) rs (pending out).
  Proof.
    iIntros (Hsafe Hrun) "Ha Hw".
    iMod (execute name s rs out t Hsafe Hrun with "Ha Hw") as "[$ H]".
    iApply (release_root p γ pool η rs out t with "H").
  Qed.
End Namespace.
