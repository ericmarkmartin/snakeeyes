From Stdlib Require Import String ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects EffectTrace ExceptionStack
  Interop Participants CallExecution Methods MethodTruth Length.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame ExpressionExact FrameControl
  FrameChecked FrameExact JobFrame ReturnInvoke HandledProgram DirectManagers ReaderManager
  VerdictResult VerdictJob.

Local Open Scope nat_scope.
Local Open Scope string_scope.

(* def __bool__(self):
       return check(self, reader())

   The checker is another Python frame. The invalid case returns
   the actual handled object, not a Boolean interpretation of it. *)
Inductive check_body := ReturnBoolean (b : bool) | ReturnActive | FailCheck.
Inductive truth_frame := BoolMethod | BoolCheck.

Definition check_statement mode : Expr.statement string :=
  Expr.Return (match mode with
    | ReturnBoolean b => Expr.Constant (if b then 0 else 1)
    | ReturnActive => Expr.Local "active"
    | FailCheck => Expr.Call (Expr.Constant 2) []
    end).
Definition check_frames mode key : expression_body string nat :=
  match key with
  | BoolMethod => Body 72 ["self"] (Pools [73;52] [])
      (Expr.Return (Expr.Call (Expr.Constant 0)
        [Expr.Local "self"; Expr.Call (Expr.Constant 1) []]))
  | BoolCheck => Body 74 ["self";"active"] (Pools [57;58;56] []) (check_statement mode)
  end.

Definition check_route {W} (s : handler_stack nat) (f : nat) (xs : list nat) (_ : W) :
    destination truth_frame (handler_stack nat) :=
  if bool_decide (f = 71 ∧ length xs = 1) then PythonFrame BoolMethod else
  if bool_decide (f = 73 ∧ length xs = 2) then PythonFrame BoolCheck else
  if bool_decide (f = 52 ∧ xs = []) then NativeEntry s else OtherEntry.

Lemma check_ready {W} mode t k f xs (w : W) :
  check_route t f xs w = PythonFrame k ->
  check_frame (check_frames mode k) (length xs) = true ∧
    Forall (live probe_heap) (body_roots (check_frames mode k)).
Proof.
  intros Hsel. unfold check_route in Hsel.
  case_bool_decide as Hmethod.
  - injection Hsel as <-. destruct Hmethod as [_ ->]. split; first done.
    apply check_roots_exact. by vm_compute.
  - case_bool_decide as Hcheck; last by case_bool_decide.
    injection Hsel as <-. destruct Hcheck as [_ ->]. split.
    + by destruct mode as [[]| |].
    + apply check_roots_exact. by vm_compute.
Qed.

Definition as_boolean (n : nat) :=
  if Nat.eqb n 57 then Some true else if Nat.eqb n 58 then Some false else None.
(* The singleton cases bypass user methods. The class lookup for
   the marker is justified below. No other object is tested in the
   checked program. *)
Definition known_slot obj : nat + bool :=
  if Nat.eqb obj 13 then inl 71 else if Nat.eqb obj 12 then inr false
  else inr (default true (as_boolean obj)).
Definition raw_answer mode active : api_result nat nat :=
  match mode with
  | ReturnBoolean b => Returned (if b then 57 else 58)
  | ReturnActive => Returned active
  | FailCheck => Raised 13
  end.
Definition checked_answer mode := decode_verdict as_boolean 16 (raw_answer mode 13).

Section Execution.
  Context {W : Type}.
  Variable impl : scope_reader W.
  Variable mode : check_body.
  Local Notation python := (frame_participant (W:=W) inspect_api (check_frames mode)).
  Local Notation native := (job_participant (methods_by_key impl) id).
  Definition check_stack s := mixed (check_route s) python native.
  Local Notation calls t := (call (stack_semantics (check_stack t))).
  Definition check_test t := slot_test check_stack t known_slot as_boolean 16.
  Definition test_code t := test_job check_stack t known_slot as_boolean 16.

  (* The direct descriptor supplies the leading self argument.
     Length conversion is left arbitrary since bool wins dispatch. *)
  Definition truth_methods t : method_model W nat unit nat := {|
    method_attrs := direct_attributes (λ _,probe_heap);
    direct_plan := λ _ f _,if Nat.eqb f 71 then Some FunctionDescriptor else None;
    call_function := calls t;
    drop_target := λ _ _ w u,u = w
  |}.

  Theorem class_truth t e len_key maximum (length_op : nat -> effect W (length_value maximum) nat)
      w answer u :
    method_truth (truth_methods (push_frame (Some e) t)) (verdict_protocol as_boolean 16)
      len_key maximum length_op 13 w answer u <-> check_test t e 13 w answer u.
  Proof.
    apply (verdict_slot as_boolean 16 (truth_methods (push_frame (Some e) t))
      len_key maximum length_op 71 13 w answer u); done.
  Qed.

  Variable w : W.
  Hypothesis Hread : exact_reads impl w.

  Lemma check_reader_at t f :
    effect_at (calls t f []) w (inspect_answer f t) w.
  Proof.
    apply (reader_call_at t impl (check_route t) python t f w); last by apply Hread.
    unfold check_route. repeat case_bool_decide; naive_solver.
  Qed.

  Lemma callback_at t x y :
    effect_at (calls t 73 [x;y]) w (raw_answer mode y) w.
  Proof.
    eapply (exact_python (check_route t) inspect_api (check_frames mode) native BoolCheck);
      first done.
    - destruct mode as [[]| |]; by eexists; reflexivity.
    - have Hfail := check_reader_at t 56. unfold check_stack in Hfail.
      destruct mode as [[]| |].
      + by apply exact_constant.
      + by apply exact_constant.
      + by apply exact_local.
      + eapply exact_call with (f:=56) (mid:=w) (xs:=[]) (ready:=w).
        * by apply exact_constant.
        * apply exact_no_args.
        * exact Hfail.
  Qed.

  Lemma bool_invoke t x :
    effect_at (calls t 71 [x]) w (raw_answer mode (seen_exception t)) w.
  Proof.
    eapply (exact_python (check_route t) inspect_api (check_frames mode) native BoolMethod);
      first done.
    - by eexists; reflexivity.
    - eapply exact_call with (f:=73) (mid:=w) (xs:=[x;seen_exception t]) (ready:=w).
      + by apply exact_constant.
      + eapply exact_cons with (mid:=w); first by apply exact_local.
        eapply exact_cons with (mid:=w); last apply exact_no_args.
        eapply exact_call with (f:=52) (mid:=w) (xs:=[]) (ready:=w) (out:=Returned (seen_exception t)).
        * by apply exact_constant.
        * apply exact_no_args.
        * exact (check_reader_at t 52).
      + apply callback_at.
  Qed.

  Theorem check_result t : effect_at (check_test t 13 13) w (checked_answer mode) w.
  Proof.
    intros r u. change (checked_verdict as_boolean 16
      (calls (push_frame (Some 13) t) 71 [13]) w r u <-> r = checked_answer mode ∧ u = w).
    rewrite checked_result. split.
    - intros (first & Hrun & ->). by apply bool_invoke in Hrun as [-> ->].
    - intros [-> ->]. exists (raw_answer mode 13). split; last done. by apply bool_invoke.
  Qed.
End Execution.
