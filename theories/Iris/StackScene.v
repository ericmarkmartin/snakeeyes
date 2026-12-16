From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects GraphEdit Methods
  VectorArguments VectorCall StackScene.
From SnakeEyes.Iris Require Import Contract Effects Methods ItemCalls MethodLookup Ownership
  OperatorPhase Realization GraphTransition GraphEdit GraphAnswer VectorDispatch StackState.

Definition find_method (p : nat * nat) w (_ : option nat) :=
  let r := resolve p.1 p.2 w in (r.1,r.2,pending r.1).
Definition capture (out : api_result (nat * bool) nat) :=
  match out with Returned p => Some p.1 | Raised _ => None end.
Definition release_target t w err := (tt,log w (DropTarget t err),err).
Definition reply (arg : nat * vector_args nat) := call_reply arg.1 (vector_positional arg.2).

Section Services.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Local Existing Instance objects_rootsG.
  Variable γ : object_names.
  Variable η χ : gname.
  Local Notation runtime := (StackState.state γ η χ).
  Local Notation hold := (root γ).

  Definition lookup := edit_step γ pool η find_method (λ _, None) capture.
  Definition release := edit_step γ pool η release_target
    (λ t, Some (method_function t)) (λ _, None).
  Definition call := graph_answer γ pool η reply.

  Lemma lookup_spec :
    ⊢ item_call_spec runtime hold hold (found_ref hold) (lookup_method model) lookup.
  Proof.
    iIntros "!>" (x n w) "Hx Hn Hw". iEval (rewrite split_state) in "Hw".
    iDestruct "Hw" as "[Hs Hl]".
    destruct (lookup_edit x n w) as (Hg & Hareas & Hlive).
    iApply (run_edit γ pool η find_method (λ _, None) capture (x,n) w None _ with "Hs []").
    - exact Hg.
    - change (available (pool (resolve x n w).2) (pending (resolve x n w).1)).
      by destruct (resolve x n w).1.
    - change (available (pool (resolve x n w).2) (capture (resolve x n w).1)).
      by destruct (resolve x n w).1.
    - done.
    - iIntros "Hs Hout". iExists (resolve x n w).2.
      iSplit; first by iPureIntro; apply exact_lookup.
      rewrite split_state Hareas. iFrame "Hs Hl Hx Hn".
      unfold find_method. cbn [fst snd]. by destruct (resolve x n w).1.
  Qed.

  Lemma release_spec :
    ⊢ target_drop_spec (methods model) runtime (λ t, hold (method_function t)) release.
  Proof.
    iIntros "!>" (t err w) "Ht Hw". iEval (rewrite split_state) in "Hw".
    iDestruct "Hw" as "[Hs Hl]".
    iApply (run_preserving γ pool η release_target (λ t, Some (method_function t))
      (λ _, None) t w err _ with "Hs Ht").
    - apply SameGraph.
    - done.
    - done.
    - iIntros "Hs _". iExists (log w (DropTarget t err)). iSplit; first done.
      rewrite split_state. by iFrame.
  Qed.

  Lemma call_spec :
    ⊢ flat_vector_spec model runtime hold None FunctionEntry call.
  Proof.
    iIntros "!>" (f [xs kw] w [Hvalid _]) "Hf Ha Hw".
    apply valid_without_names in Hvalid as [Hkw Hlive]. change (kw = []) in Hkw. subst kw.
    iEval (rewrite split_state) in "Hw". iDestruct "Hw" as "[Hs Hl]".
    iApply (run_answer γ pool η reply (f,VectorArgs xs []) w _ with "Hs").
    - apply SameGraph.
    - change (live (pool w) (result_id (answer f xs w))).
      pose proof (answer_live f xs w Hlive) as Hout. by destruct (answer f xs w).
    - iIntros "Hs Hv". iExists (log w (Enter f xs)).
      iSplit; first by iPureIntro; apply exact_direct.
      rewrite split_state. by iFrame.
  Qed.

  Lemma realize_lookup : realizable lookup.
  Proof. apply realize_edit. Qed.
  Lemma realize_release : realizable release.
  Proof. apply realize_edit. Qed.
  Lemma realize_call : realizable call.
  Proof. apply realize_answer. Qed.
End Services.
