From iris.base_logic.lib Require Import iprop.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop NativeStack.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionOwnership ExpressionBoundary
  ExpressionFrame StackProgram SortServices SortOperations Block BlockCheck BlockTyping BlockBody
  BlockProgram BlockCapture SavedGlobalModel SavedGlobalProgram SavedGlobalSupport.

(* A prefix with no direct runtime services may still run arbitrary
   nested functions. The sufficient premise below works for every
   possible successor, including different worlds after those calls. *)
Lemma services_prefix {W : Type} `{Countable Id, !objectsG Σ Id}
    (api : expression_runtime W Id) table inputs γ heap (roots : root_policy Σ W Id)
    policy prefix rest :
  service_sites policy prefix = [] ->
  (∀ stack w, services api table inputs γ heap roots policy stack rest w) ->
  ∀ stack w, services api table inputs γ heap roots policy stack (prefix ++ rest) w.
Proof.
  induction prefix as [|op prefix IH]; first done.
  cbn [service_sites]. destruct (needs_service policy op) eqn:Hneed; first done.
  intros Hprefix Hrest stack w. split; first by rewrite Hneed. intros. by apply IH.
Qed.

Section Ownership.
  Context `{!objectsG Σ nat}.
  Variable γ : object_names.
  Variable refresh : bool.
  Local Notation actual := (capture_api refresh).
  Local Notation extra := (global_extra γ).
  Local Notation needs inputs := (services actual target_table inputs γ binding_heap
    (private_roots extra) SharedCalls).
  Local Notation sites program := (block_services actual target_table γ binding_heap
    (private_roots extra) SharedCalls program).

  Lemma need_target inputs rest :
    (∀ stack w, needs inputs stack rest w) ->
    ∀ stack w, needs inputs stack (load_target ++ rest) w.
  Proof.
    intros Hnext stack w. eapply services_name with (x:=12); first done.
    split; [intros _; apply target_support|]. intros. apply Hnext.
  Qed.

  Lemma need_arguments inputs stack w :
    needs inputs stack repeated_arguments w.
  Proof.
    apply (services_prefix _ _ _ _ _ _ _ [ReadLocal 0;ReadLocal 0]
      (load_target ++ [ReadLocal 4;InvokeObject 1;ReadLocal 0;InvokeObject 4])); first done.
    apply need_target. intros. by apply no_services.
  Qed.

  Lemma need_choice (again : bool) inputs stack w :
    needs inputs stack ((if again then load_target else [ReadLocal 1]) ++ repeated_arguments) w.
  Proof.
    destruct again.
    - exact (need_target inputs repeated_arguments (need_arguments inputs) stack w).
    - exact (services_prefix actual target_table inputs γ binding_heap (private_roots extra)
        SharedCalls [ReadLocal 1] repeated_arguments eq_refl (need_arguments inputs) stack w).
  Qed.

  (* The callback result occurs three times. The load rules ensure
     each use gets its own root, even if the callable or another
     argument already has the same identity. *)
  Lemma capture_services w :
    sites (capture_code refresh) (body_inputs outer_args) w.
  Proof.
    split.
    - apply (need_target _ []); intros. done.
    - intros f t Hf. split; first by apply no_services.
      intros v u Hv. exact (need_choice refresh _ [] u).
  Qed.

  Lemma capture_ready key f xs w :
    global_dispatch f xs w = PythonFrame key ->
    block_ready actual (capture_blocks refresh) (capture_calls refresh) γ binding_heap extra key f xs w.
  Proof.
    intros Hsel. apply global_python in Hsel. destruct key; destruct Hsel as [-> Hargs].
    - subst xs. eapply (block_on_stack global_dispatch binding_api (capture_blocks refresh)
        (callbacks (reject_call 7)) _ _ _ _ _ _ _ (capture_code refresh)).
      + apply capture_checked.
      + constructor; first by exists (global_plain [16]).
        constructor; [by exists (global_plain [])|done].
      + apply capture_services.
    - subst xs. eapply (block_on_stack global_dispatch binding_api (capture_blocks refresh)
        (callbacks (reject_call 7)) _ _ _ _ _ _ _
        (ReturnCode [ReadLocal 0;LoadNameLiteral 0;LookupAttribute])).
      + done.
      + constructor; first by exists (global_plain [15]).
        constructor; [by exists (global_plain [])|done].
      + cbn [block_services]. eapply services_local with (v:=ObjectValue 2); first done.
        eapply services_name with (x:=13); first done.
        split; last done. intros _. apply switch_support.
    - eapply (block_on_stack global_dispatch binding_api (capture_blocks refresh)
        (callbacks (reject_call 7)) _ _ _ _ _ _ _ (ReturnCode [ReadLocal 2])).
      + by rewrite Hargs.
      + constructor; [by exists (global_plain [])|done].
      + by apply no_services.
  Qed.
End Ownership.
