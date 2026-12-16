From stdpp Require Import countable list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack CallExecution
  Attributes ContextManager ExceptionStack.
From SnakeEyes.Iris Require Import ContextScope.
From SnakeEyes.Palladium Require Import Language StackWP Phases PrimitiveJob ManagerControl.

(* The manager's body is a unary callable. The methods are the
   objects obtained by binding, so __enter__ takes no further argument.
   The caller supplies the identity of None and traceback information. *)
Record manager_services (W Id Slot : Type) `{Countable Id} := ManagerServices {
  special_methods : attribute_model W Id Slot Id;
  missing_error : manager_method -> Id -> W -> Id;
  none_value : Id;
  error_class : W -> Id -> Id;
  error_trace : W -> Id -> option Id;
  exit_verdict : Id -> Id -> effect W bool Id
}.
Arguments ManagerServices {W Id Slot _ _} _ _ _ _ _ _.
Arguments special_methods {W Id Slot _ _} _.
Arguments missing_error {W Id Slot _ _} _.
Arguments none_value {W Id Slot _ _} _.
Arguments error_class {W Id Slot _ _} _.
Arguments error_trace {W Id Slot _ _} _.
Arguments exit_verdict {W Id Slot _ _} _.

Definition exit_parameters {Id} (none : Id) (a : exit_arguments Id Id) :=
  match a with
  | NoException => [none;none;none]
  | Handling _ cls x tb => [cls;x;default none tb]
  end.

Definition in_handler {Id} s (a : exit_arguments Id Id) :=
  match a with
  | NoException => s
  | Handling e _ _ _ => push_frame (Some e) s
  end.

Definition perform_effect {W A E} (op : effect W A E) (σ : W * option E)
    (r : api_result A E) (τ : W * option E) :=
  σ.2 = None ∧ op σ.1 r τ.1 ∧ τ.2 = pending r.

Definition do_restore {W Id} e (v : api_result bool Id) (σ : W * option Id)
    (_ : unit) (τ : W * option Id) :=
  σ.2 = pending v ∧ τ = (σ.1,pending (@resolve_exception Id Id e v)).

Section Stack.
  Context {W Slot Frame Native C K : Type} `{Countable Id}.
  Local Notation result := (api_result Id Id).
  Local Notation state := (W * option Id)%type.
  Variable p : handler_stack Id -> procedures W Id Id Frame Native C K.
  Variable s : handler_stack Id.
  Variable config : manager_services W Id Slot.
  Variable block : Id.
  Local Notation dispatch t := (call (stack_semantics (p t))).
  Local Notation args := (exit_parameters (none_value config)).

  Definition stack_context : context_model W Id Slot Id := {|
    methods := special_methods config;
    missing_method := λ which x w e u, e = missing_error config which x w ∧ u = w;
    drop_temporary := λ _ _ w u, u = w;
    invoke_enter := λ f, dispatch s f [];
    exception_class := error_class config;
    exception_value := id;
    exception_trace := error_trace config;
    invoke_exit := λ f a, dispatch (in_handler s a) f (args a);
    test_exit_result := exit_verdict config;
    finish_handling := λ _ _ _ w u, u = w
  |}.

  Definition stack_block v := dispatch s block [v].

  (* The setup transition reads the actual post-body world, clears
     the pending indicator and enters the corresponding handled scope. *)
  Definition enter_exit (r : result) (σ : state) xs (τ : state) :=
    σ.2 = pending r ∧ xs = args (exit_args stack_context σ.1 r) ∧ τ = (σ.1,None).

  Definition invoke_exit_job saved r :=
    with_setup (enter_exit r) (stack_sequence (p (exit_stack s r)))
      (λ xs, Dispatching saved xs []).

  Definition manager_calls : manager_jobs state Id Id Id :=
    ManagerJobs
      (λ k, primitive_job (perform_effect (bind_method stack_context k.1 k.2)))
      (λ _, primitive_job (λ σ (_ : unit) τ, τ = σ))
      (λ f, Job (stack_sequence (p s)) (Dispatching f [] []))
      (λ v, Job (stack_sequence (p s)) (Dispatching block [v] []))
      (λ k, invoke_exit_job k.1 k.2)
      (λ k, primitive_job (perform_effect (exit_verdict config k.1 k.2)))
      (λ k, primitive_job (do_restore k.1.2 k.2)).
End Stack.
