From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language Expression ExpressionEval ExpressionMachine
  ExpressionCompiler ExpressionRuns ExpressionOwnership ExpressionTyping ExpressionTraceOwnership.

(* Isolate one instruction of a checked expression. The prefix owns all
   live operands, including values computed before any nested argument
   calls. A separate implementation of the instruction must supply the
   actual result roots, the unconsumed operands and the updated world. *)
Module ServiceSite.
Section Trace.
  Context {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Local Notation action := (instruction_effect api table inputs).
  Local Notation run := (expression_observation api table inputs Possible).

  Definition before prefix stack w target mid :=
    stack_eval api table inputs Possible prefix stack w
      (λ values t, values = target ∧ t = mid) (λ _ _, False).

  Definition after stack op suffix answer t out final :=
    run (expression_next stack op suffix answer) (t,pending answer)
      (λ r σ, r = out ∧ σ = (final,pending out)).

  Lemma compose prefix op suffix stack w target mid answer t out final :
    before prefix stack w target mid ->
    action op target mid answer t ->
    after target op suffix answer t out final ->
    run (Evaluating stack (prefix ++ op :: suffix)) (w,None)
      (λ r σ, r = out ∧ σ = (final,pending out)).
  Proof.
    induction prefix as [|head prefix IH] in stack,w |- *.
    - intros [-> ->] Ha Hrest. apply observe_machine_step.
      do 2 eexists. split; [econstructor; exact Ha|exact Hrest].
    - intros ([v|e] & u & Hstep & Hmore) Ha Hrest; last done.
      apply expression_invoke. exists (Returned v), u. split; first done.
      exact (IH (v :: drop (arity head) stack) u Hmore Ha Hrest).
  Qed.
End Trace.

Section Ownership.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable policy : root_policy Σ W Id.
  Variable post : expression_result Id -> W -> Prop.
  Local Notation frame := (protected_frame γ heap policy).
  Local Notation active := (active_roots table inputs).
  Local Notation caller := (input_roots table inputs).
  Local Notation typed := (expression_typed api table inputs γ heap policy post).

  Theorem enter prefix rest stack w target mid :
    typed stack (prefix ++ rest) w ->
    before api table inputs prefix stack w target mid ->
    frame (active stack) w None ==∗
    frame (active target) mid None ∗ ⌜typed target rest mid⌝.
  Proof.
    induction prefix as [|op prefix IH] in stack,w |- *.
    - intros Htyped [<- <-]. iIntros "$". done.
    - intros Htyped ([v|e] & u & Ha & Hmore); last done.
      inversion Htyped as [|? ? ? ? Hsupport Hnext Hfailed]; subst.
      iIntros "H". iMod (Hsupport with "H") as "[_ Hrun]".
      iMod ("Hrun" $! (Returned v) u with "[//]") as "H".
      iMod (resume_temporaries table inputs γ heap policy stack (arity op) v u with "H") as "H".
      by iApply (IH _ _ (Hnext v u Ha) Hmore with "H").
  Qed.

  (* On failure the suffix has no transitions and its saved operands
     go away. The raised object remains rooted as the pending error. *)
  Theorem leave stack op suffix mid answer t out final :
    typed stack (op :: suffix) mid ->
    instruction_effect api table inputs op stack mid answer t ->
    after api table inputs stack op suffix answer t out final ->
    frame (result_roots answer ++ active stack) t (pending answer) ==∗
    frame (result_roots out ++ caller) final (pending out) ∗ ⌜post out final⌝.
  Proof.
    intros Htyped Ha Hrest.
    inversion Htyped as [|? ? ? ? Hsupport Hnext Hfailed]; subst.
    iIntros "H". destruct answer as [v|e].
    - iMod (resume_temporaries table inputs γ heap policy stack (arity op) v t with "H") as "H".
      by iApply (typed_replay api table inputs γ heap policy post _ _ _ _ _
        (Hnext v t Ha) Hrest with "H").
    - rewrite /after expression_complete in Hrest. destruct Hrest as [<- [= <-]].
      iMod (release_temporaries γ heap policy [e] (stack_roots stack) caller t (Some e)
        with "H") as "H".
      iModIntro. iFrame. iPureIntro. by apply Hfailed.
  Qed.
End Ownership.
End ServiceSite.
