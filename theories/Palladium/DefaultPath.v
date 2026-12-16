From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Text Interop
  Participants CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects
  ExpressionExact ExpressionFrame FrameControl FrameSteps ParticipantSum MemberInvocation ParameterPlan
  KeywordExpression KeywordPack KeywordNative KeywordMember KeywordExtension
  SavedGlobalModel DefaultModel DefaultProgram.

Local Open Scope string_scope.

Definition packed_default := [3;2;12].
Definition default_tag := Some (site_shape call_site).

Lemma new_default_selected phase :
  keyword_request default_strings default_signature (true,phase) default_tag packed_default =
    Some (3,[2;12]).
Proof.
  apply requests_exact. exists (default_values 2), (default_packet (true,phase) 2), [].
  split; first done. split; first done. split; [apply default_selected|apply default_assignment].
Qed.

Section Paths.
  Context {W Native C K : Type}.
  Variable api : expression_runtime W nat.
  Variable tm : text_model W nat nat.
  Variable signature : W -> nat -> option (parameter_layout * list nat).
  Variable choose : nat -> list nat -> W ->
    destination (default_frame + option keyword_shape) Native.
  Variable native : participant W nat nat (option Native) C K.
  Local Notation host := (frame_services api default_bodies tm signature 7).
  Local Notation frames := (frame_participant api default_bodies).
  Local Notation adapter := (keyword_participant tm signature 7).
  Local Notation p := (mixed choose host native).
  Local Notation m := (stack_semantics p).
  Local Notation actual := (replace_calls api (call m)).
  Local Notation forward := (member_tail_call api default_bodies host
    (left_member frames adapter) choose native).

  Lemma caller_path v reply u :
    choose 10 [3] v = PythonFrame (inl DefaultMain) ->
    effect_at (lookup_field api 2 13) v reply u ->
    ∀ out t, call m 10 [3] v out t <->
      match reply with
      | Returned x => call m 8 [3;x;12] u out t
      | Raised e => out = Raised e ∧ t = u
      end.
  Proof.
    intros Hselect Hget.
    pose args := [Expr.Local "choose";read_before_call;Expr.NameLiteral 0].
    have Hread : expression_at actual site_pool (body_locals (default_bodies DefaultMain) [3])
      read_before_call v (tagged_exit ObjectValue reply) u.
    { eapply exact_get with (x:=2) (name:=13).
      - apply exact_constant. done.
      - apply exact_constant. done.
      - exact Hget. }
    have Hargs : arguments_at actual site_pool (body_locals (default_bodies DefaultMain) [3])
      args v (match reply with Returned x => Returned [3;x;12] | Raised e => Raised e end) u.
    { destruct reply as [x|e].
      - eapply exact_cons; [apply exact_local;done|].
        eapply exact_cons; first exact Hread.
        eapply exact_cons; [apply (exact_literal _ _ _ _ _ target_key);done|apply exact_no_args].
      - eapply later_error; [apply exact_local;done|by apply first_error]. }
    pose proof (forward DefaultMain 10 [3] v (Expr.Constant 0) args (Returned 8) v
      _ u Hselect ltac:(by eexists;reflexivity) eq_refl
      ltac:(apply exact_constant;done) (λ _ _, Hargs)) as Hcall.
    by destruct reply.
  Qed.

  Local Notation member := (nested_member (right_member frames adapter)
    (python_member choose host native)).
  Lemma adapter_path u :
    choose 8 packed_default u = PythonFrame (inr default_tag) ->
    keyword_request tm signature u default_tag packed_default = Some (3,[2;12]) ->
    ∀ out t, call m 8 packed_default u out t <-> call m 3 [2;12] u out t.
  Proof.
    intros Hselect Hreq out t.
    change (choose 8 packed_default u = member_label member default_tag) in Hselect.
    rewrite (call_selected m _ _ _ _ Hselect) (member_keywords tm signature 7 p member).
    by rewrite Hreq.
  Qed.

  Lemma choose_path u reply z :
    choose 3 [2;12] u = PythonFrame (inl DefaultSelect) ->
    effect_at (lookup_field api 2 13) u reply z ->
    ∀ out t, call m 3 [2;12] u out t <->
      match reply with
      | Returned f => call m f [12] z out t
      | Raised e => out = Raised e ∧ t = z
      end.
  Proof.
    intros Hselect Hget.
    apply (forward DefaultSelect 3 [2;12] u read_in_body [Expr.Local "trigger"] reply z
      (Returned [12]) z Hselect); [by eexists;reflexivity|done| |].
    - eapply exact_get with (x:=2) (name:=13).
      + apply exact_local. done.
      + apply (exact_literal _ _ _ _ _ trigger_key). done.
      + exact Hget.
    - intros. eapply exact_cons; [apply exact_local;done|apply exact_no_args].
  Qed.

  (* Only the surviving prefix is required. In the first-error
     case, neither adapter lookup nor the second read needs a proof.
     On success the third-party implementation receives object 12
     even if the declaration has changed back by this point. *)
  Theorem default_path phase v u z :
    choose 10 [3] v = PythonFrame (inl DefaultMain) ->
    effect_at (lookup_field api 2 13) v (getter_reply (false,phase)) u ->
    (phase ≠ Some false ->
      choose 8 packed_default u = PythonFrame (inr default_tag) ∧
      keyword_request tm signature u default_tag packed_default = Some (3,[2;12]) ∧
      choose 3 [2;12] u = PythonFrame (inl DefaultSelect) ∧
      effect_at (lookup_field api 2 13) u (getter_reply (true,phase)) z) ->
    ∀ out t, call m 10 [3] v out t <->
      match phase with
      | Some false => out = Raised 7 ∧ t = u
      | Some true => out = Raised 7 ∧ t = z
      | None => call m 5 [12] z out t
      end.
  Proof.
    intros Hselect Hget Hrest out t. rewrite (caller_path _ _ _ Hselect Hget).
    destruct phase as [[|]|]; try done.
    all: destruct (Hrest ltac:(done)) as (Hadapter & Hreq & Hbody & Hfield);
      exact (iff_trans (adapter_path u Hadapter Hreq out t)
        (choose_path u _ z Hbody Hfield out t)).
  Qed.
End Paths.
