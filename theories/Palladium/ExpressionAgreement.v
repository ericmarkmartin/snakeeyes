From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language Expression ExpressionMachine ExpressionFrame
  ExpressionOwnership ExpressionTyping BlockRefinement Lockstep SequentialAgreement.

(* Evidence is needed only at the operand stacks and worlds reached
   from this entry. Equivalence of a step includes all error outcomes
   and post-states. A raised exception abandons the suffix. *)
Module AtEntry.
  Section Code.
    Context {W Id : Type}.
    Variable a b : expression_runtime W Id.
    Variable table : pools Id.
    Variable inputs : list (datum Id).
    Local Notation action m := (instruction_effect m table inputs).

    Fixpoint compatible code stack w :=
      match code with
      | [] => True
      | op::rest =>
          (∀ r t, action a op stack w r t <-> action b op stack w r t) ∧
          (∀ v t, action a op stack w (Returned v) t ->
            compatible rest (v :: drop (arity op) stack) t)
      end.

    Definition invariant (q : expression_process Id) (s : machine_state W Id) :=
      match q,s with
      | Evaluating stack code,(w,None) => compatible code stack w
      | _,_ => True
      end.

    (* Deterministic prefixes need no separate definition of
       reachability. Each rule leaves just the actual continuation. *)
    Lemma determined op code stack w out t :
      effect_at (action a op stack) w out t ->
      effect_at (action b op stack) w out t ->
      match out with
      | Returned v => compatible code (v :: drop (arity op) stack) t
      | Raised _ => True
      end -> compatible (op::code) stack w.
    Proof.
      intros Ha Hb Hnext. split; first by intros r u; rewrite Ha Hb.
      intros v u H. apply Ha in H as [<- <-]. done.
    Qed.

    Lemma forward :
      agrees_on (expression_sequence a table inputs)
        (expression_sequence b table inputs) invariant.
    Proof.
      intros p σ q τ Hinv Hstep. destruct Hstep as [stack op code w out t Hrun|v w].
      - destruct Hinv as [Heq Hnext]. split; first by constructor; apply Heq.
        destruct out as [v|e]; [by apply Hnext|done].
      - split; [constructor|done].
    Qed.

    Lemma backward :
      agrees_on (expression_sequence b table inputs)
        (expression_sequence a table inputs) invariant.
    Proof.
      intros p σ q τ Hinv Hstep. destruct Hstep as [stack op code w out t Hrun|v w].
      - destruct Hinv as [Heq Hnext]. apply Heq in Hrun.
        split; first by constructor.
        destruct out as [v|e]; [by apply Hnext|done].
      - split; [constructor|done].
    Qed.

    Theorem safe code stack w post :
      compatible code stack w ->
      (adequate (Λ:=expression_machine a table inputs) NotStuck (Evaluating stack code)
        (w,None) post <->
       adequate (Λ:=expression_machine b table inputs) NotStuck (Evaluating stack code)
        (w,None) post).
    Proof.
      intros H. split.
      - exact (prefix_safe _ _ _ forward backward (Evaluating stack code) (w,None) post (λ _,eq_refl) H).
      - exact (prefix_safe _ _ _ backward forward (Evaluating stack code) (w,None) post (λ _,eq_refl) H).
    Qed.

    Context `{Countable Id, !objectsG Σ Id}.
    Variable γ : object_names.
    Variable heap : W -> object_heap Id.
    Variable policy : root_policy Σ W Id.
    Variable post : expression_result Id -> W -> Prop.
    Local Notation typed m := (expression_typed m table inputs γ heap policy post).

    Theorem transfer code stack w :
      compatible code stack w ->
      typed a stack code w -> typed b stack code w.
    Proof.
      intros Hagree Htyped. induction Htyped as [v w Hv|stack op code w Hop _ IH Herror].
      - by constructor.
      - destruct Hagree as [Heq Hnext]. constructor.
        + iApply (supports_equivalent with "[]"); last by iApply Hop.
          intros r u. symmetry. apply Heq.
        + intros v u Hr. apply Heq in Hr. by apply (IH _ _ Hr), Hnext.
        + intros e u Hr. by apply Herror, Heq.
    Qed.
  End Code.

  Lemma symmetric {W Id : Type} (a b : expression_runtime W Id) table inputs code stack w :
    compatible a b table inputs code stack w ->
    compatible b a table inputs code stack w.
  Proof.
    induction code as [|op code IH] in stack,w |- *; first done.
    intros [Heq Hnext]. split; first by intros; symmetry; apply Heq.
    intros v t Hrun. by apply IH, Hnext, Heq.
  Qed.

  Section Frame.
    Context {W Id : Type} `{EqDecision Name}.
    Variable a b : expression_runtime W Id.
    Variable body : expression_body Name Id.

    Theorem same_frame xs code w r t :
      lower_frame body xs = Some code ->
      compatible a b (body_pool body) (body_inputs xs) code [] w ->
      (frame_execution body a xs w r t <-> frame_execution body b xs w r t).
    Proof.
      intros Hcode Hentry. split; intros (ops & n & Hops & Hsteps);
        rewrite Hcode in Hops; injection Hops as <-;
        exists code,n; (split; [exact Hcode|]).
      - exact (proj1 (prefix_steps _ _ _ (forward a b _ _) (backward a b _ _)
          (Evaluating [] code) (w,None) n [] _ Hentry) Hsteps).
      - exact (proj2 (prefix_steps _ _ _ (forward a b _ _) (backward a b _ _)
          (Evaluating [] code) (w,None) n [] _ Hentry) Hsteps).
    Qed.
  End Frame.
End AtEntry.
