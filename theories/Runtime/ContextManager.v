From Stdlib Require Import ZArith Ascii String ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Objects Attributes.

(* One synchronous context manager. The body includes binding the value
   produced by __enter__, so a failure during assignment also calls __exit__. *)
Inductive manager_method := EnterMethod | ExitMethod.

Definition method_name (which : manager_method) : list Z :=
  List.map (λ c, Z.of_nat (nat_of_ascii c)) (list_ascii_of_string
    (match which with EnterMethod => "__enter__" | ExitMethod => "__exit__" end)%string).

(* NoException represents three Python None arguments. During handling,
   the original exception is active, with a clear pending indicator. *)
Inductive exit_arguments (Id E : Type) :=
| NoException
| Handling (original : E) (cls instance : Id) (traceback : option Id).
Arguments NoException {Id E}.
Arguments Handling {Id E} _ _ _ _.

(* A normal return, break or continue can be represented in A. Suppression
   resumes execution after the block without a pending transfer of control. *)
Inductive completion (A : Type) :=
| Completed (value : A)
| Suppressed.
Arguments Completed {A} _.
Arguments Suppressed {A}.

Definition resolve_exception {A E} (original : E) (verdict : api_result bool E) :
    api_result (completion A) E :=
  match verdict with
  | Returned true => Returned Suppressed
  | Returned false => Raised original
  | Raised replacement => Raised replacement
  end.

Record context_model (W Id Slot E : Type) `{Countable Id} := {
  methods : attribute_model W Id Slot E;
  missing_method : manager_method -> Id -> W -> E -> W -> Prop;
  (* Releasing a temporary preserves the pending indicator but can run code. *)
  drop_temporary : Id -> option E -> W -> W -> Prop;
  (* Includes releasing the bound enter method once it has returned. *)
  invoke_enter : Id -> W -> api_result Id E -> W -> Prop;
  exception_class : W -> E -> Id;
  exception_value : E -> Id;
  exception_trace : W -> E -> option Id;
  invoke_exit : Id -> exit_arguments Id E -> W -> api_result Id E -> W -> Prop;
  (* Truth conversion can reenter the runtime and can itself raise.
     It consumes the result of the exit method. *)
  test_exit_result : E -> Id -> W -> api_result bool E -> W -> Prop;
  (* Release the saved method and restore the previous handled exception.
     The third argument is the outgoing pending error, if any. *)
  finish_handling : Id -> E -> option E -> W -> W -> Prop
}.
Arguments context_model _ _ _ _ {_ _}.
Arguments methods {W Id Slot E _ _} _.
Arguments missing_method {W Id Slot E _ _} _.
Arguments drop_temporary {W Id Slot E _ _} _.
Arguments invoke_enter {W Id Slot E _ _} _.
Arguments exception_class {W Id Slot E _ _} _.
Arguments exception_value {W Id Slot E _ _} _.
Arguments exception_trace {W Id Slot E _ _} _.
Arguments invoke_exit {W Id Slot E _ _} _.
Arguments test_exit_result {W Id Slot E _ _} _.
Arguments finish_handling {W Id Slot E _ _} _.

Section Manager.
  Context {W Slot E : Type} `{Countable Id}.
  Variable model : context_model W Id Slot E.
  Local Notation attrs := (methods model).

  (* Special lookup bypasses the instance dictionary. A descriptor may
     return a different object and change the world before the next lookup. *)
  Definition bind_method which x w out after :=
    match class_field (graph attrs w) (ancestors attrs w) x (method_name which) with
    | None => exists e, out = Raised e /\ missing_method model which x w e after
    | Some d =>
        match getter (descriptor attrs w d) with
        | None => out = Returned d /\ after = w
        | Some g => invoke_get attrs g d x w out after
        end
    end.

  (* Consume the manager and produce the two bound methods. Look up
     __exit__ after binding __enter__ but before invoking it. *)
  Inductive capture (x : Id) (w : W) : api_result (Id * Id) E -> W -> Prop :=
  | EnterLookupFailed e mid after :
      bind_method EnterMethod x w (Raised e) mid ->
      drop_temporary model x (Some e) mid after ->
      capture x w (Raised e) after
  | ExitLookupFailed enter first e mid cleanup after :
      bind_method EnterMethod x w (Returned enter) first ->
      bind_method ExitMethod x first (Raised e) mid ->
      drop_temporary model enter (Some e) mid cleanup ->
      drop_temporary model x (Some e) cleanup after ->
      capture x w (Raised e) after
  | Captured enter saved first mid ready :
      bind_method EnterMethod x w (Returned enter) first ->
      bind_method ExitMethod x first (Returned saved) mid ->
      drop_temporary model x None mid ready ->
      capture x w (Returned (enter, saved)) ready.

  (* On failure no exit call is made. On success keep the bound exit
     method alongside the value passed to the body. *)
  Inductive enter_context (x : Id) (w : W) : api_result (Id * Id) E -> W -> Prop :=
  | CaptureFailed e after :
      capture x w (Raised e) after -> enter_context x w (Raised e) after
  | EnterFailed enter saved ready e mid after :
      capture x w (Returned (enter, saved)) ready ->
      invoke_enter model enter ready (Raised e) mid ->
      drop_temporary model saved (Some e) mid after ->
      enter_context x w (Raised e) after
  | Entered enter saved ready value after :
      capture x w (Returned (enter, saved)) ready ->
      invoke_enter model enter ready (Returned value) after ->
      enter_context x w (Returned (saved, value)) after.

  Lemma entered_with_saved_exit x w saved value after :
    enter_context x w (Returned (saved, value)) after ->
    exists enter first mid ready,
      bind_method EnterMethod x w (Returned enter) first /\
      bind_method ExitMethod x first (Returned saved) mid /\
      drop_temporary model x None mid ready /\
      invoke_enter model enter ready (Returned value) after.
  Proof.
    intros Henter. inversion Henter; subst.
    match goal with Hc : capture _ _ _ _ |- _ => inversion Hc; subst end.
    eauto 8.
  Qed.

  Context {A : Type}.
  Local Notation outcome := (api_result (completion A) E).

  Definition exit_args w (reason : api_result A E) : exit_arguments Id E :=
    match reason with
    | Returned _ => NoException
    | Raised e => Handling e (exception_class model w e) (exception_value model e)
                            (exception_trace model w e)
    end.

  Definition finish_exit saved (reason : api_result A E) (reply : api_result Id E)
      (mid : W) (out : outcome) (after : W) :=
    match reason, reply with
    | Returned value, Returned obj =>
        out = Returned (Completed value) /\
        exists cleanup, drop_temporary model saved None mid cleanup /\
                        drop_temporary model obj None cleanup after
    | Returned _, Raised e =>
        out = Raised e /\ drop_temporary model saved (Some e) mid after
    | Raised original, Raised e =>
        out = Raised e /\ finish_handling model saved original (Some e) mid after
    | Raised original, Returned obj =>
        exists verdict ready,
          test_exit_result model original obj mid verdict ready /\
          out = resolve_exception original verdict /\
          finish_handling model saved original
            (match out with Returned _ => None | Raised e => Some e end) ready after
    end.

  Definition leave_context saved reason w out after :=
    exists reply mid, invoke_exit model saved (exit_args w reason) w reply mid /\
                      finish_exit saved reason reply mid out after.

  (* The saved bound method is used directly. No second lookup is
     performed in the potentially very different world after the body. *)
  Variable body : Id -> W -> api_result A E -> W -> Prop.

  Inductive with_context (x : Id) (w : W) : outcome -> W -> Prop :=
  | SetupFailed e after :
      enter_context x w (Raised e) after -> with_context x w (Raised e) after
  | RunBody saved value entered reason mid out after :
      enter_context x w (Returned (saved, value)) entered ->
      body value entered reason mid ->
      leave_context saved reason mid out after ->
      with_context x w out after.

  Lemma exit_error_replaces saved reason e mid out after :
    finish_exit saved reason (Raised e) mid out after -> out = Raised e.
  Proof. destruct reason; intros [Hout _]; done. Qed.

  Lemma normal_exit_ignores_result saved value obj mid out after :
    finish_exit saved (Returned value) (Returned obj) mid out after ->
    out = Returned (Completed value).
  Proof. intros [Hout _]. done. Qed.

  Lemma exceptional_exit_decision saved e obj mid out after verdict :
    (forall result ready, test_exit_result model e obj mid result ready -> result = verdict) ->
    finish_exit saved (Raised e) (Returned obj) mid out after ->
    out = resolve_exception e verdict.
  Proof.
    intros Htest (result & ready & Hcall & -> & _). by rewrite (Htest _ _ Hcall).
  Qed.

  (* A suppressed outcome witnesses all four successful transitions,
     including an exceptional body and a truthy return from the saved exit. *)
  Lemma suppression_trace x w after :
    with_context x w (Returned Suppressed) after ->
    exists saved value entered e mid obj tested ready,
      enter_context x w (Returned (saved, value)) entered /\
      body value entered (Raised e) mid /\
      invoke_exit model saved (exit_args mid (Raised e)) mid (Returned obj) tested /\
      test_exit_result model e obj tested (Returned true) ready /\
      finish_handling model saved e None ready after.
  Proof.
    intros Hrun. inversion Hrun as [|saved value entered reason mid out final Henter Hbody Hleave]; subst.
    destruct Hleave as (reply & tested & Hexit & Hfinish).
    destruct reason as [a|e], reply as [obj|err]; simpl in Hfinish;
      try by destruct Hfinish as [Hbad _]; discriminate.
    destruct Hfinish as (verdict & ready & Htest & Hout & Hrestore).
    destruct verdict as [[]|err]; try discriminate. eauto 14.
  Qed.
End Manager.
