From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects ImportHooks HookProgram
  HookReload ReloadProgram ReloadLedger ReloadRunner.
From SnakeEyes.Iris Require Import Contract Loan LoanFrame ObjectCall Publication Ownership
  UnaryRefinement ImportHooks CountedTransition PrivateReply RegisteredCall RegisteredResult
  RegisteredReload.

Section Reference.
  Context {S : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable c : callbacks S Id.
  Variable pool : object_heap Id.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation m := (public c).
  Local Notation q := (ReloadProgram.counted c).
  Local Notation key := (library_key c).
  Local Notation hold := (root γ).
  Local Notation pair := (kept (hold key) hold).
  Local Notation current := (private_roots γ pool η).
  Local Notation stored := (counted γ pool η).
  Local Notation result := (returned γ pool η).
  Local Notation f := (entry c pool γ η).
  Local Notation g := (both c pool γ η).
  Local Notation ledger := (track_reload m q (linked c)).

  Definition runtime := reserved (hold key) current.

  Theorem hidden : supported c pool -> ⊢ loan_operation runtime hold hold (reload m) f.
  Proof.
    intros Hsafe. rewrite /runtime -loan_frame.
    iApply (hide γ pool η pair (reload m) (reload q) f ledger).
    iApply (implement c pool γ η Hsafe).
  Qed.

  Theorem hidden_both :
    supported c pool -> ⊢ loan_operation runtime hold hold (import_then_reload c) g.
  Proof.
    intros Hsafe. rewrite /runtime -loan_frame.
    iApply (hide γ pool η pair (import_then_reload c) (counted_then_reload c) g
      (track_both c)). iApply (implement_both c pool γ η Hsafe).
  Qed.

  (* The static importlib key is part of the runtime protocol.
     The caller brings only a module handle. *)
  Theorem publish {A P Hnd V K} (ops : hooks S A Id P Id)
      receive (resolve : binding Σ Hnd Id)
      (denotes : V -> option K -> Prop) owns (give : binding Σ (api_result Id Id) V) :
    compatible m (project ops) -> supported c pool ->
    loan_spec runtime receive hold resolve -∗ publication_spec runtime hold denotes owns give -∗
    reload_spec ops runtime receive
      (owned_binding denotes owns (loan_binding resolve (publish_binding f give))).
  Proof.
    iIntros (Hfit Hsafe) "Hresolve Hgive".
    iApply (unary_refines runtime receive (reload m) (reload (project ops)) _
      (λ x,refines_reload _ _ x Hfit)).
    iApply (publish_loan runtime receive hold hold resolve denotes owns give
      _ f with "Hresolve Hgive []").
    iApply (hidden Hsafe).
  Qed.

  Theorem execute obj s rs out next :
    supported c pool -> run_reload c obj s = (out,next) ->
    pair obj -∗ stored s rs None ==∗ pair obj ∗ result rs out next.
  Proof.
    iIntros (Hsafe Hnext) "Hpair Hw".
    iApply (RegisteredCall.execute γ pool η pair (reload m) (reload q) f ledger
      obj (run_reload c obj) s rs out next (realize c pool γ η) (reload_ok c obj) Hnext
      with "[] Hpair Hw"). iApply (implement c pool γ η Hsafe).
  Qed.

  Theorem execute_both obj s rs out next :
    supported c pool -> run_both c obj s = (out,next) ->
    pair obj -∗ stored s rs None ==∗ pair obj ∗ result rs out next.
  Proof.
    iIntros (Hsafe Hnext) "Hpair Hw".
    iApply (RegisteredCall.execute γ pool η pair (import_then_reload c)
      (counted_then_reload c) g (track_both c) obj (run_both c obj) s rs out next
      (realize_both c pool γ η) (both_ok c obj) Hnext with "[] Hpair Hw").
    iApply (implement_both c pool γ η Hsafe).
  Qed.

  Corollary close_both obj s rs out next :
    supported c pool -> run_both c obj s = (out,next) ->
    pair obj -∗ stored s rs None ==∗ pair obj ∗
      stored (close (cache_ops (imports c)) out next) rs (pending out).
  Proof.
    iIntros (Hsafe Hnext) "Hpair Hw".
    iMod (execute_both _ _ _ _ _ Hsafe Hnext with "Hpair Hw") as "[$ H]".
    iApply (release_root _ γ pool η rs out next with "H").
  Qed.
End Reference.
