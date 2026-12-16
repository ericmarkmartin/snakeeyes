From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Lockstep ReturnObject FrameLink FrameExecution.

(* A fixed trace includes an execution and excludes all other counts,
   results and final states. Only the actions actually performed must
   be deterministic. Safety, including the absence of stuck prefixes,
   is proved separately using the semantic typing rules. *)
Section Fixed.
  Context {W Id Slot F : Type}.
  Variable m : runtime_model W Id Slot F.
  Local Definition side := Sequential Finished finished (transition m) (language_laws m).
  Implicit Types (p q : process Id F) (σ τ υ : machine_state W Id)
    (out : outcome Id) (n : nat).

  Definition fixed_frame p σ n out τ := ∀ k result final,
    frame_steps m p σ k (Finished result) final <->
      k = n ∧ result = out ∧ final = τ.

  Lemma fixed_final out σ : fixed_frame (Finished out) σ 0 out σ.
  Proof. intros k result final. rewrite finished_frame. intuition congruence. Qed.

  Lemma fixed_step p σ q τ n out υ :
    transition m p σ q τ ->
    (∀ other state, transition m p σ other state -> other = q ∧ state = τ) ->
    fixed_frame q τ n out υ -> fixed_frame p σ (S n) out υ.
  Proof.
    intros Hstep Hunique Hnext [|k] result final.
    - split; last by intros [Hbad _]. inversion 1; subst. inversion Hstep.
    - rewrite /frame_steps (sequential_more side). split.
      + intros (r & ρ & Hactual & Hrest). destruct (Hunique _ _ Hactual) as [-> ->].
        apply Hnext in Hrest as (-> & -> & ->). done.
      + intros ([= ->] & -> & ->). exists q, τ. split; first exact Hstep. by apply Hnext.
  Qed.

  Lemma fixed_constant xs zs z w :
    fixed_frame (InFrame xs zs (ReturnConstant z)) (w,None) 1 (Returned z) (w,None).
  Proof. eapply fixed_step; [apply ConstantStep|by intros ? ? Hs; inversion Hs|apply fixed_final]. Qed.

  Lemma fixed_raise xs zs i e w :
    xs !! i = Some e -> exception_instance m w e ->
    fixed_frame (InFrame xs zs (RaiseLocal i)) (w,None) 1 (Raised e) (w,Some e).
  Proof.
    intros Hi He. eapply fixed_step; [eapply RaiseStep; [exact Hi|done]| |apply fixed_final].
    intros ? ? Hs. inversion Hs; subst. split; congruence.
  Qed.

  Lemma fixed_capture xs zs e handler w n out τ :
    fixed_frame (InFrame (e::xs) zs handler) (w,None) n out τ ->
    fixed_frame (Catching xs zs e handler) (w,Some e) (S n) out τ.
  Proof.
    intros Hnext. eapply fixed_step; [apply CaptureStep| |exact Hnext].
    by intros ? ? Hs; inversion Hs.
  Qed.

  Lemma fixed_read xs zs j i x next w r after n out τ :
    xs !! j = Some x ->
    (∀ v mid, read_payload m i x w v mid <-> v = r ∧ mid = after) ->
    fixed_frame (bind_object xs zs next r) (after,pending r) n out τ ->
    fixed_frame (InFrame xs zs (BindItem j i next)) (w,None) (S n) out τ.
  Proof.
    intros Hj Hread Hnext. eapply fixed_step.
    - eapply BindItemStep; [exact Hj|apply (Hread r after); done].
    - intros ? ? Hs. inversion Hs; subst.
      lazymatch goal with
      | Ha : read_payload _ _ ?y _ _ _ |- _ =>
        assert (Heq : y = x) by congruence; rewrite Heq in Ha;
        by apply Hread in Ha as [-> ->]
      end.
    - exact Hnext.
  Qed.

  Lemma fixed_try xs zs f j x next failure w r after n out τ :
    xs !! j = Some x ->
    (∀ v mid, invoke_callback m f x w v mid <-> v = r ∧ mid = after) ->
    fixed_frame (try_resume xs zs next failure r) (after,pending r) n out τ ->
    fixed_frame (InFrame xs zs (TryCall f j next failure)) (w,None) (S n) out τ.
  Proof.
    intros Hj Hcall Hnext. eapply fixed_step.
    - eapply TryCallStep; [exact Hj|apply (Hcall r after); done].
    - intros ? ? Hs. inversion Hs; subst.
      lazymatch goal with
      | Ha : invoke_callback _ _ ?y _ _ _ |- _ =>
        assert (Heq : y = x) by congruence; rewrite Heq in Ha;
        by apply Hcall in Ha as [-> ->]
      end.
    - exact Hnext.
  Qed.
End Fixed.

Section Return.
  Context {W Id Slot F : Type}.
  Variable m : runtime_model W Id Slot F.

  Lemma fixed_before_return {A} (action : Id -> W -> A -> W -> Prop) x w r after :
    (∀ v mid, action x w v mid <-> v = r ∧ mid = after) ->
    ∀ v mid, before_return action x (w,None) v mid <-> v = r ∧ mid = (after,None).
  Proof.
    intros H v [mid channel]. rewrite /before_return H /=.
    split; [by intros (_ & [-> ->] & ->)|by intros [-> [= -> ->]]].
  Qed.

  Lemma fixed_publish xs zs j x w :
    xs !! j = Some x ->
    fixed_frame (return_model m) (InFrame xs zs (ReturnObject j)) ((w,None),None)
      2 (Returned 0%Z) ((w,Some x),None).
  Proof.
    intros Hj. eapply fixed_step.
    - eapply CallStep with (x := x) (r := Returned tt) (after := (w,Some x)); done.
    - intros ? ? Hs. inversion Hs; subst.
      lazymatch goal with
      | Ha : invoke_callback _ _ ?y _ _ _ |- _ =>
        assert (Heq : y = x) by congruence; subst y; by destruct Ha as (_ & -> & ->)
      end.
    - apply fixed_constant.
  Qed.

  Theorem fixed_link p σ first r w next last out τ :
    fixed_frame (return_model m) p σ first (result_status r)
      ((w,result_channel r),pending_error r) ->
    fixed_frame m (start_caller r next) (w,pending_error r) last out τ ->
    ∀ k result final, linked_run m (Callee p next) (inl σ) k result final <->
      k = first + S last ∧ result = out ∧ final = τ.
  Proof.
    intros Hfirst Hlast k result final. rewrite run_callee. split.
    - intros (answer & mid & a & b & -> & Hcallee & Hcaller).
      apply Hfirst in Hcallee as (-> & Hstatus & Hworld).
      have Heq : answer = r by destruct answer, r; simpl in *; congruence.
      subst answer. injection Hworld as ->. apply Hlast in Hcaller as (-> & -> & ->). done.
    - intros (-> & -> & ->). exists r, w, first, last. split; first done.
      split; [by apply Hfirst|by apply Hlast].
  Qed.
End Return.
