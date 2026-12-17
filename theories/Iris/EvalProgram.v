From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Evaluation CacheProgram EvalStages EvalProgram.
From SnakeEyes.Iris Require Import Contract Ownership Loan ResultLoan ScalarLoan Relinquish
  CountedTransition RegisteredReply RegisteredBorrow RegisteredDrop RegisteredResult
  RegisteredCall PrivateReply Realization EvalStages.

Section Program.
  Context {S A : Type} `{Countable Id}.
  Variable c : callbacks S A Id.
  Variable pool : object_heap Id.
  Local Notation plain := (evaluate (Runtime.EvalProgram.public c)).
  Local Notation observed := (evaluate (Runtime.EvalProgram.counted c)).
  Local Notation no := (λ _,None).

  Record supported := {
    builtins_ok : ready pool Some (Runtime.EvalProgram.find c);
    function_ok : ready pool Some (build c);
    activation_ok : ready pool no (prepare c);
    result_ok : ready pool Some (dispatch c)
  }.

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation hold := (root γ).
  Local Notation current := (registered γ pool η).
  Local Notation store := (CountedTransition.counted γ pool η).
  Local Notation result := (returned γ pool η).
  Local Notation call item f := (answer γ pool η item f).
  Local Notation find := (λ env : environment Id,Runtime.EvalProgram.find c (global_dict env)).
  Local Notation create := (λ a : environment Id * Id,Runtime.EvalProgram.construct c a.1 a.2).
  Local Notation enter := (λ a : environment Id * Id,Runtime.EvalProgram.initialize c a.1 a.2).
  Local Notation borrowed := (RegisteredBorrow.reserved (Σ:=Σ) pool).

  Definition services := Entries (call no find) (call Some create) (call no enter)
    (call Some (dispatch c)) (RegisteredDrop.entry γ pool η Some (release c)).
  Definition entry := EvalStages.entry services.

  Lemma realize : realizable entry.
  Proof.
    apply EvalStages.realize. repeat apply conj;
      first [apply realize_answer|apply RegisteredDrop.realize].
  Qed.

  Variable args : environment Id -> iProp Σ.

  (* The builtins result is live in the fixed pool. No additional
     root is inserted by the lookup. The preparation state belongs
     to the interpreter, so dispatch receives just an activation id. *)
  Theorem implement : supported -> ⊢ loan_operation current args hold observed entry.
  Proof.
    intros Hsafe.
    iApply (EvalStages.implement (Runtime.EvalProgram.counted c) current args hold
      borrowed scalar services).
    iSplit.
    { iApply (RegisteredBorrow.implement γ pool η find args).
      intros env s. apply (builtins_ok Hsafe). }
    iSplit.
    { iApply (relinquish current args borrowed hold
        (Runtime.EvalStages.create (Runtime.EvalProgram.counted c)) (call Some create)).
      iApply (implement_reply γ pool η Some create (together args borrowed)).
      intros a s. apply (function_ok Hsafe). }
    iSplit.
    { iApply (implement_reply γ pool η no enter (together args hold)).
      intros a s. apply (activation_ok Hsafe). }
    iSplit.
    { iApply (consume_loan current scalar hold).
      iApply (implement_reply γ pool η Some (dispatch c) scalar (result_ok Hsafe)). }
    iApply (RegisteredDrop.implement γ pool η Some (release c)).
  Qed.

  Local Notation account :=
    (λ env,track_evaluate (Runtime.EvalProgram.public c) (Runtime.EvalProgram.counted c) env
      (linked c)).

  Lemma hidden : supported ->
    ⊢ loan_operation (private_roots γ pool η) args hold plain entry.
  Proof.
    intros Hsafe. iApply (hide γ pool η args plain observed entry account).
    iApply (implement Hsafe).
  Qed.

  Theorem execute env s rs out t :
    supported -> Runtime.EvalProgram.run c env s = (out,t) ->
    args env -∗ store s rs None ==∗ args env ∗ result rs out t.
  Proof.
    iIntros (Hsafe Hrun) "Ha Hw".
    iApply (RegisteredCall.execute γ pool η args plain observed entry account env
      (Runtime.EvalProgram.run c env) s rs out t realize (run_ok c env) Hrun with "[] Ha Hw").
    iApply (implement Hsafe).
  Qed.
End Program.
