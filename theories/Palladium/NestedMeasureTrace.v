From Stdlib Require Import Lia.
From iris.program_logic Require Import language.
From SnakeEyes.Runtime Require Import Result Effects CallStack.
From SnakeEyes.Palladium Require Import ExpressionFrame StackWP ForcedSteps ForcedStack ForcedReturn
  BlockResume SavedGlobalModel SavedGlobalProgram BoxedModel NestedMeasure NestedCaller
  NestedCallerSteps NestedExpandedSteps NestedCompactSteps.

(* Counts are relative to the chosen participant boundary. In particular,
   the compact service is one transition including all nested calls. *)
Definition nested_cost profile w :=
  match w with
  | PickInstalled =>
      match profile with Expanded => 31 | Compressed => 13 | Inlined => 6 end
  | PickAndRaise =>
      match profile with Expanded => 26 | Compressed => 12 | Inlined => 5 end
  | EchoInstalled => 11
  end.

Local Notation trace profile mode := (forced (stack_sequence (nested_program profile mode))).
Local Notation append := (forced_append _ _ _ _ _ _ _ _ _).
Local Notation start := (Dispatching 10 [2] []).

(* The saved value and the callee's argument stay in the first saved
   activation. The second is the suspended caller waiting for an object. *)
Lemma nested_changed mode abort :
  let w := original_binding abort in
  trace Expanded mode (16 + (4 + response_steps (switch_answer w))) start (w,None)
    (Returning (switch_answer w) [inl measurement_save; inl query_save])
    (EchoInstalled,pending (switch_answer w)).
Proof.
  intros w.
  pose proof (append (expanded_entry mode [inl query_save] w)
      (append (expanded_suspend mode _ abort) (expanded_change mode _ w))) as H.
  destruct abort. all: exact (append (query_request Expanded mode [] w eq_refl) H).
Qed.

Theorem nested_forced profile mode w :
  trace profile mode (nested_cost profile w) start (w,None)
    (CallStack.Finished (query_result w)) (EchoInstalled,pending (query_result w)).
Proof.
  destruct w; last apply query_rebound.
  - destruct profile.
    + exact (append (nested_changed mode false)
        (append (expanded_after_switch mode _) (query_unwind Expanded mode (Raised 19)))).
    + exact (append (query_request Compressed mode [] PickInstalled eq_refl)
        (append (compressed_steps mode _ false) (query_unwind Compressed mode (Raised 19)))).
    + exact (append (inlined_steps mode [] false)
        (force_finish (nested_program Inlined mode) EchoInstalled (Raised 19))).
  - destruct profile.
    + exact (append (nested_changed mode true)
        (append (expanded_abort mode _) (query_unwind Expanded mode (Raised 7)))).
    + exact (append (query_request Compressed mode [] PickAndRaise eq_refl)
        (append (compressed_steps mode _ true) (query_unwind Compressed mode (Raised 7)))).
    + exact (append (inlined_steps mode [] true)
        (force_finish (nested_program Inlined mode) EchoInstalled (Raised 7))).
Qed.

Theorem nested_exact_trace profile mode w n out σ :
  nsteps (Λ:=stack_language (nested_program profile mode)) n ([start],(w,None)) []
    ([CallStack.Finished out],σ) <->
  n = nested_cost profile w ∧ out = query_result w ∧ σ = (EchoInstalled,pending out).
Proof.
  rewrite (forced_exact _ _ _ _ _ _ _ _ _ (nested_forced profile mode w)).
  split; intros [-> [-> ->]]; done.
Qed.

Lemma nested_strict w :
  nested_cost Inlined w < nested_cost Compressed w ∧
  nested_cost Compressed w < nested_cost Expanded w <-> selected_target w = 5.
Proof. destruct w; cbn; lia. Qed.
