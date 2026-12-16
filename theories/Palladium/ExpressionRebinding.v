From Stdlib Require Import String ZArith Lia ssreflect.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Length Integral Boxing
  Text Metadata CodeNames GlobalLookup.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEval
  ExpressionEffects ExpressionLower ExpressionRuns ExpressionLength.

Local Open Scope string_scope.

(* return len(switch())

   switch installs a new global len. The next lookup sees the new
   function, while the in-flight call retains its original callable.
   Identities are distinct from scalar payloads, including seven. *)
Inductive identity := LenName | Original | Replacement | Switch | Receiver | Seven
  | NameError | NotCallable | ArgumentError | SizeError | MemoryError | Yes | No.
Inductive mode := Normal | FailArgument | FailSize | FailBox.
Record environment := Scope {
  global_len : option identity;
  builtin_len : option identity;
  behavior : mode
}.
Definition changed w := Scope (Some Replacement) (builtin_len w) (behavior w).
Definition initial b := Scope None (Some Original) b.

Definition spelling := Metadata.ascii "len".
Definition table : pools identity := Pools [] [(LenName,spelling)].
Definition strings : text_model environment identity identity := {|
  payload := λ _ x, match x with LenName => Some spelling | _ => None end;
  exact_string := λ _ x, match x with LenName => true | _ => false end;
  utf8_cache := λ _ _, None;
  utf8_cache_plain := ltac:(intros; discriminate);
  make_text := λ _ _ _ _, False;
  fail_text := λ _ _ _ _, False;
  xid_start := λ _, false;
  xid_continue := λ _, false
|}.

Lemma valid_spelling w : names_valid strings w (name_literals table).
Proof.
  constructor; last constructor. split; first done.
  unfold valid_text, codepoint. cbn. repeat constructor; done.
Qed.

Definition read_name (get : environment -> option identity) x :
    effect environment (option identity) identity :=
  λ w, succeed (match x with LenName => get w | _ => None end) w.
Definition fail (err : identity) (w : environment) e after := e = err /\ after = w.
Definition resolve_len :=
  resolve_name (read_name global_len) (read_name builtin_len) (λ _, fail NameError).

(* The successful branch returns a cached object. The other scalar
   tested here is 300, for which allocation can fail. *)
Definition integers : integral_model environment identity identity := {|
  integer_payload := λ _ x, match x with Seven => Some 7%Z | _ => None end;
  invoke_index := λ _, impossible_effect;
  raise_integer := λ _, fail NotCallable;
  build_int := λ z, if Z.eqb z 7 then succeed Seven else reject (fail MemoryError);
  exact_integer := λ _ x, x = Seven;
  boolean := λ b, if b then Yes else No
|}.
Definition small := make_length (m:=1000) 7 ltac:(lia).
Definition large := make_length (m:=1000) 300 ltac:(lia).
Definition measure (_ : identity) : effect environment (length_value 1000) identity :=
  λ w, match behavior w with
       | FailSize => reject (fail SizeError) w
       | FailBox => succeed large w
       | _ => succeed small w
       end.
Definition switch : effect environment identity identity :=
  λ w out after, out = match behavior w with
    | FailArgument => Raised ArgumentError | _ => Returned Receiver end /\ after = changed w.
Definition invoke f xs : effect environment identity identity :=
  match f, xs with
  | Original, [x] => boxed_size integers measure x
  | Replacement, [x] => succeed x
  | Switch, [] => switch
  | _, _ => reject (fail NotCallable)
  end.
Definition api := ExpressionRuntime resolve_len (λ _ _, impossible_effect) invoke
  1000 measure (box_integer integers).
Definition locals := [("switch", ObjectValue Switch)].
Definition argument := Expr.Call (Expr.Local "switch") [].
Definition program := global_unary 0 argument.
Definition code := [LoadNameLiteral 0; ResolveGlobal; ReadLocal 0; InvokeObject 0; InvokeObject 1].
Definition fast := [ReadLocal 0; InvokeObject 0; MeasureLength; MakeInteger].

Example lower_call :
  lower_return (frame_layout table locals) program = Some code.
Proof. reflexivity. Qed.
Example lower_specialized :
  lower_return (frame_layout table locals) (explicit_length argument) = Some fast.
Proof. reflexivity. Qed.

Lemma lookup_initial b :
  effect_at (resolve_len LenName) (initial b) (Returned Original) (initial b).
Proof. apply (builtin_value _ _ _ _ _ (initial b)); by intros out next. Qed.
Lemma lookup_again w :
  effect_at (resolve_len LenName) (changed w) (Returned Replacement) (changed w).
Proof. apply global_value. by intros out next. Qed.
Lemma original_is_builtin : builtin_length api integers Original.
Proof. by intros x w out after. Qed.

Lemma boxing_progress : can_box_lengths api integers.
Proof.
  intros x w n mid _. unfold box_length, box_integer, construct.
  cbn [build_int integers]. destruct (Z.eqb_spec (length_Z n) 7) as [Hz|Hz].
  - exists (Returned Seven), mid. by rewrite Hz.
  - exists (Raised MemoryError), mid. split; last done. by exists MemoryError.
Qed.

Definition lang := expression_machine api table locals.*2.
Theorem specialize_initial b post :
  adequate (Λ:=lang) NotStuck (Evaluating [] code) (initial b,None) post <->
  adequate (Λ:=lang) NotStuck (Evaluating [] fast) (initial b,None) post.
Proof.
  exact (specialize_length_safe api integers table locals argument 0 LenName Original
    spelling (initial b) code fast eq_refl eq_refl (lookup_initial b) original_is_builtin
    lower_call lower_specialized post boxing_progress).
Qed.

Definition answer (b : mode) : api_result identity identity :=
  match b with
  | FailArgument => Raised ArgumentError
  | FailSize => Raised SizeError
  | FailBox => Raised MemoryError
  | Normal => Returned Seven
  end.

Lemma reject_at {A : Type} e w :
  effect_at (reject (A:=A) (fail e)) w (Raised e) w.
Proof.
  intros out after. split.
  - by intros (err & -> & -> & ->).
  - intros [-> ->]. by exists e.
Qed.

Lemma boxed_at w :
  behavior w <> FailArgument ->
  effect_at (invoke Original [Receiver]) w (answer (behavior w)) w.
Proof.
  intros H. unfold invoke, boxed_size. destruct (behavior w) eqn:Hmode; try contradiction.
  - eapply chain_success_at with (value:=small) (mid:=w).
    + intros out after. by rewrite /measure Hmode.
    + intros out after. unfold box_length, box_integer, construct.
      split; first by intros [Hrun _]. intros [-> ->]. done.
  - apply chain_error_at. intros out after. rewrite /measure Hmode. apply reject_at.
  - eapply chain_success_at with (value:=large) (mid:=w).
    + intros out after. by rewrite /measure Hmode.
    + intros [x|e] after.
      * split; [intros [[err [Hbad _]] _]|intros [Hbad _]]; discriminate.
      * unfold box_length. rewrite box_integer_raised. apply reject_at.
Qed.

(* First lookup and switch invocation are observed separately. A
   failed switch never invokes the captured callable. *)
Lemma evaluated w f mode post :
  effect_at (resolve_len LenName) w (Returned f) w ->
  evaluate_return api table locals mode program w post <->
    match behavior w with
    | FailArgument => post (Raised ArgumentError) (changed w)
    | _ => observe_effect mode (invoke f [Receiver]) (changed w)
        (λ v, post (Returned (ObjectValue v))) (λ e, post (Raised e))
    end.
Proof.
  intros Hget.
  cbn [program argument global_unary evaluate_return evaluate evaluate_all followed].
  rewrite /followed /= !observe_success.
  rewrite (observe_lift ObjectValue (resolve_len LenName)).
  rewrite (observe_at _ _ _ _ _ _ _ Hget) /= !observe_success.
  rewrite (observe_lift ObjectValue switch).
  have Hswitch : effect_at switch w
      (match behavior w with FailArgument => Raised ArgumentError | _ => Returned Receiver end)
      (changed w) by intros r next.
  rewrite (observe_at _ _ _ _ _ _ _ Hswitch). destruct (behavior w); simpl;
    try done; exact (observe_lift ObjectValue (invoke f [Receiver]) mode (changed w)
      (λ v, post (Returned v)) (λ e, post (Raised e))).
Qed.

Lemma initial_result b mode post :
  evaluate_return api table locals mode program (initial b) post <->
  post (tagged_exit ObjectValue (answer b)) (changed (initial b)).
Proof.
  rewrite (evaluated _ _ _ _ (lookup_initial b)) /=.
  have Hbox := boxed_at (changed (initial b)).
  destruct b; try done; specialize (Hbox ltac:(done));
    by rewrite (observe_at _ _ _ _ _ _ _ Hbox).
Qed.

Lemma next_result w mode post :
  behavior w <> FailArgument ->
  evaluate_return api table locals mode program (changed w) post <->
  post (Returned (ObjectValue Receiver)) (changed w).
Proof.
  intros H. rewrite (evaluated _ _ _ _ (lookup_again w)) /=.
  destruct (behavior w); try contradiction; by rewrite observe_success.
Qed.

Definition rebound := Scope None (Some Replacement) Normal.
Definition absent := Scope None None Normal.

Lemma rebound_result how post :
  evaluate_return api table locals how program rebound post <->
  post (Returned (ObjectValue Receiver)) (changed rebound).
Proof.
  have Hlookup : effect_at (resolve_len LenName) rebound (Returned Replacement) rebound.
  { apply (builtin_value _ _ _ _ _ rebound); by intros out next. }
  by rewrite (evaluated _ _ _ _ Hlookup) /= observe_success.
Qed.

Lemma absent_result how post :
  evaluate_return api table locals how program absent post <->
  post (Raised NameError) absent.
Proof.
  have Hlookup : effect_at (resolve_len LenName) absent (Raised NameError) absent.
  { intros out after. unfold resolve_len.
    rewrite (unbound _ _ _ _ _ absent absent); [apply reject_at|by intros|by intros]. }
  cbn [program argument global_unary evaluate_return evaluate evaluate_all followed].
  rewrite /followed /= !observe_success (observe_lift ObjectValue (resolve_len LenName)).
  by rewrite (observe_at _ _ _ _ _ _ _ Hlookup).
Qed.

Definition observed w out after :=
  let r := tagged_exit ObjectValue out in
  adequate (Λ:=lang) NotStuck (Evaluating [] code) (w,None)
    (λ answer final, answer = r ∧ final = (after,pending r)) ∧
  ∃ steps, nsteps (Λ:=lang) steps ([Evaluating [] code],(w,None)) []
    ([Complete r],(after,pending r)).

Lemma observe_code w out after :
  (forall how post, evaluate_return api table locals how program w post <->
    post (tagged_exit ObjectValue out) after) -> observed w out after.
Proof.
  intros H. split.
  - apply (proj1 (lower_return_safe api table locals _ _ lower_call w _)). by apply H.
  - apply (proj1 (lower_return_possible api table locals _ _ lower_call w _ _)). by apply H.
Qed.

Example builtin_captured :
  observed (initial Normal) (Returned Seven) (changed (initial Normal)).
Proof. apply observe_code. apply initial_result. Qed.
Example next_call_uses_shadow :
  observed (changed (initial Normal)) (Returned Receiver) (changed (initial Normal)).
Proof. apply observe_code. intros. by apply next_result. Qed.
Example replaced_builtin :
  observed rebound (Returned Receiver) (changed rebound).
Proof. apply observe_code. apply rebound_result. Qed.
Example missing_skips_operand :
  observed absent (Raised NameError) absent.
Proof. apply observe_code. apply absent_result. Qed.
Example argument_failure :
  observed (initial FailArgument) (Raised ArgumentError) (changed (initial FailArgument)).
Proof. apply observe_code. apply initial_result. Qed.
Example measurement_failure :
  observed (initial FailSize) (Raised SizeError) (changed (initial FailSize)).
Proof. apply observe_code. apply initial_result. Qed.
Example construction_failure :
  observed (initial FailBox) (Raised MemoryError) (changed (initial FailBox)).
Proof. apply observe_code. apply initial_result. Qed.
