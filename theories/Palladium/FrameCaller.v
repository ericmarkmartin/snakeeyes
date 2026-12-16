From Stdlib Require Import String ssreflect.
From iris.base_logic.lib Require Import iprop.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEval
  ExpressionEffects ExpressionFrame ExpressionEntry ExpressionCalls FrameOpenTyping FrameBody.

Local Open Scope string_scope.

Definition caller_body {Id} (code : Id) :=
  Body code ["fn";"x"] (Pools [] []) (return_call "fn" "x").

Lemma lower_caller {Id} (code fn x : Id) :
  lower_frame (caller_body code) [fn;x] = Some caller_code.
Proof. reflexivity. Qed.

Lemma caller_body_execution {W Id} (api : expression_runtime W Id) code fn x w out after :
  frame_execution (caller_body code) api [fn;x] w out after <->
    call_object api fn [x] w out after.
Proof.
  rewrite (frame_execution_source _ _ _ _ _ _ _ (lower_caller code fn x)).
  cbn [caller_body body_statement].
  rewrite (@evaluate_local_call string String.string_dec W Id api _
    (body_locals (caller_body code) [fn;x]) "fn" "x" fn x eq_refl eq_refl).
  split.
  - intros ([v|e] & next & Hrun & Hpost); destruct out; simpl in Hpost;
      destruct Hpost as [Heq Hstate]; simplify_eq; done.
  - intros Hrun. exists out, after. split; first done. by destruct out.
Qed.

(* Only the actual selected callable and argument are needed. No
   deterministic result, lack of mutation or distinctness of f, fn
   and x is required. The proof uses the linking rule at InvokeObject. *)
Lemma caller_open {W Frame Native : Type} `{Countable Id, !objectsG Σ Id}
    (api : expression_runtime W Id) (bodies : Frame -> expression_body string Id)
    (m : call_semantics W Id Id Frame Native) γ heap extra key f fn x w code :
  bodies key = caller_body code ->
  live (heap w) code ->
  (∀ out after, call_object api fn [x] w out after ->
    enter m (PythonFrame key) f [fn;x] w out after) ->
  stack_frame_ready (Σ := Σ) api bodies m γ heap extra key f [fn;x] w.
Proof.
  intros Hbody Hlive Henter. rewrite /stack_frame_ready Hbody.
  exists caller_code. split; first apply lower_caller.
  split; first by constructor; [done|constructor].
  eapply frame_local with (v := ObjectValue fn); first done.
  eapply frame_local with (v := ObjectValue x); first done.
  apply (frame_invoke _ _ _ _ _ _ _ fn [x] [] []).
  - intros y after Hcall. constructor. exists (Returned y). split; first done. by apply Henter.
  - intros e after Hcall. exists (Raised e). split; first done. by apply Henter.
Qed.
