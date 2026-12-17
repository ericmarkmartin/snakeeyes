From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop NativeExamples
  Participants CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionProduct PrivateExample FrameControl StackProgram
  ParticipantSum MemberRuns TailService GetterHeap GetterModel GetterProgram GetterOutcome
  DoubleRead DoubleReadPaths DoubleReadSafety.
From SnakeEyes.CAPI Require Import NativeMachine.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection CallbackBounds
  FrameTailCallbacks GetterHistory.
From SnakeEyes.CAPI Require Import NativeHistory NativeCapacity.

Local Open Scope nat_scope.
Import Reads.
Local Notation world := ((access_state * list nat) * state)%type.

Definition used_echo (alias : bool) w := if alias then false else calls_getter_echo w.
Definition read_frames alias w := if used_echo alias w then 1 else 0.
Definition read_log alias w (log : list nat) := if used_echo alias w then 14 :: log else log.

Section History.
  Variable first : bool.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation lifted := (extended_api (Aux:=list nat) access_api).
  Local Notation choose := (method_select (Aux:=list nat) dispatch).
  Local Notation fail := (extended_fallback (Aux:=list nat) (reject_call (W:=access_state) 7)).
  Local Notation frames := (frame_participant lifted (bodies first)).
  Local Notation plan := (λ v : world, access_plan (erase v)).
  Local Notation requests := (tail_service plan).
  Local Notation combined := (participant_sum frames requests).
  Local Notation frame_member := (left_member frames requests).
  Local Notation native := (methods ptr syms log_hold fail).
  Definition compiled_reads := generated_frame_host dispatch access_api (bodies first)
    access_plan 7 ptr syms (log_hold (W:=access_state) (Id:=nat)).
  Local Notation p := compiled_reads.
  Local Notation m := (stack_semantics p).
  Local Notation invoke := (call m).
  Local Notation member := (nested_member (right_member frames requests)
    (python_member choose combined native)).

  Lemma compiled_pick a b v :
    effect_at (invoke 22 [a;b]) v (Returned (if first then a else b)) v.
  Proof. by apply (picker_path first lifted _ frame_member choose native). Qed.

  Lemma compiled_read w (log : list nat) σ r t :
    invoke 3 [2;6] ((w,log),σ) r t <->
    match w with
    | Installed false => invoke 8 [14] ((Replaced,log),σ) r t
    | Installed true => r = Raised 7 ∧ t = ((Replaced,log),σ)
    | Replaced => r = Returned 13 ∧ t = ((Replaced,log),σ)
    end.
  Proof.
    eapply iff_trans; first exact (selected_tail plan p member tt 3 [2;6] ((w,log),σ)
      eq_refl r t).
    destruct w as [abort|]; last done.
    eapply iff_trans; first exact (reader_getter_path first lifted _ frame_member choose native
      14 2 1 ((Installed abort,log),σ) (access_answer 8 (Installed abort)) ((Replaced,log),σ)
      eq_refl (extend_effect_at _ _ _ _ σ
        (extend_effect_at _ _ _ _ log (access_target_at (Installed abort)))) r t).
    by destruct abort.
  Qed.

  Lemma compiled_hold log :
    call_bound syms (invoke 8 [14]) (Replaced,log) 1 (Returned 14) (Replaced,14 :: log).
  Proof. by apply (bound_echo choose combined ptr syms log_hold fail). Qed.

  (* The C call sees the committed replacement. Even the path that
     discards the first operand runs Echo on the displaced descriptor.
     Conversely every native choice of fresh slots can participate in
     the whole execution. *)
  Theorem compiled_read_trace alias w log σ r t :
    linked syms σ ->
    (invoke 24 [22;reader_id alias;2] ((w,log),σ) r t <->
      r = double_result first alias w ∧
      if used_echo alias w then invoke 8 [14] ((Replaced,log),σ) (Returned 14) t
      else t = ((double_after alias w,log),σ)).
  Proof.
    intros Hlink.
    rewrite (two_read_path first lifted _ frame_member choose native 22
      (reader_id alias) 2 ((w,log),σ) eq_refl) /read_requests.
    destruct alias.
    - cbn [reader_id].
      rewrite !(chain_at _ _ _ _ _ (compiled_pick 2 6 _)).
      rewrite compiled_pick. by destruct first.
    - have Hsecond : ∀ l τ, effect_at (invoke 3 [2;6]) ((Replaced,l),τ)
          (Returned 13) ((Replaced,l),τ).
      { intros l τ. exact (compiled_read Replaced l τ). }
      cbn [reader_id]. destruct w as [[|]|].
      + exact (chain_error_at _ _ 7 _ _ (compiled_read (Installed true) log σ) r t).
      + split.
        * intros (out & [v τ] & Hfirst & Hrest). apply compiled_read in Hfirst.
          destruct (proj1 (compiled_hold log σ Hlink) _ _ _ Hfirst) as [-> [-> _]].
          rewrite (chain_at _ _ _ _ _ (Hsecond _ _)) compiled_pick in Hrest.
          destruct Hrest as [-> ->]. split; last exact Hfirst. by destruct first.
        * intros [-> Hfirst]. destruct t as [v τ].
          destruct (proj1 (compiled_hold log σ Hlink) _ _ _ Hfirst) as [_ [-> _]].
          exists (Returned 14),((Replaced,14 :: log),τ). split; first by apply compiled_read.
          rewrite (chain_at _ _ _ _ _ (Hsecond _ _)) compiled_pick. by destruct first.
      + rewrite !(chain_at _ _ _ _ _ (Hsecond _ _)). rewrite compiled_pick. by destruct first.
  Qed.

  Theorem compiled_read_history alias w log :
    call_bound syms (invoke 24 [22;reader_id alias;2]) (w,log) (read_frames alias w)
      (double_result first alias w) (double_after alias w,read_log alias w log).
  Proof.
    intros σ Hlink.
    unfold read_frames, read_log.
    have Htrace := λ r t, compiled_read_trace alias w log σ r t Hlink.
    destruct (used_echo alias w) eqn:Huse.
    - have Hreplace : double_after alias w = Replaced by destruct alias.
      rewrite Hreplace.
      destruct (compiled_hold log σ Hlink) as [Hall Hexit].
      split.
      + intros r u τ. rewrite Htrace. intros [-> Hrun].
        by destruct (Hall _ _ _ Hrun) as [_ H].
      + intros Hspace. destruct (Hexit Hspace) as (τ & Hcall & Hp).
        exists τ. rewrite Htrace. done.
    - split.
      + intros r u τ. rewrite Htrace. intros [-> [= -> ->]].
        split; first done. split; [done|apply preserved_refl].
      + intros _. exists σ. rewrite Htrace. split; [done|apply preserved_refl].
  Qed.
End History.
