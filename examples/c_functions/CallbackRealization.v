From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop NativeExamples CallStack Participants
  CallExecution NativeStack NativeStackRuns OpenExecution LocalNative.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame FrameControl FrameExtension StackRuns.
From SnakeEyes.CAPI Require Import NativeMachine NativeStart NativePair NativeReturn NativeHistory
  NativeResume NativeCapacity NativeFallback.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackExecution CallbackProjection.

Section Witnesses.
  Context `{EqDecision Name} {W Id Frame Aux : Type}.
  Variable select_entry : Id -> list Id -> W -> destination Frame callback.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body Name Id.
  Variable fallback : positional W Id Id.
  Variable ptr : pointers Id.
  Variable syms : symbols.
  Variable retain : Id -> W * Aux -> W * Aux.
  Local Notation base := (abstract_methods select_entry api bodies fallback).
  Local Notation concrete := (generated_methods select_entry api bodies fallback ptr syms retain).
  Local Notation high := (stack_semantics base).
  Local Notation low := (stack_semantics concrete).
  Local Notation python := (frame_participant api bodies).
  Local Notation low_api := (extended_api (Aux:=Aux) api).
  Local Notation lifted := (frame_participant low_api bodies).
  Local Notation choose := (method_select (Aux:=Aux) select_entry).
  Local Notation fail := (extended_fallback (Aux:=Aux) fallback).
  Hypothesis Harity : ∀ f xs w k, select_entry f xs w = NativeEntry k -> ∃ x, xs = [x].
  Hypothesis Hretain : ∀ x w, (retain x w).1 = w.1.

  (* Produce a finite bound on the simultaneously live native frames
     from the actual abstract derivation. Successive calls reuse space.
     Suspended native callers add one frame to the callee's bound. *)
  Definition realizes : positional W Id Id :=
    λ f xs w out u, ∃ n, ∀ i σ, linked syms σ -> capacity σ n ->
      ∃ j τ, call low f xs ((w,i),σ) out ((u,j),τ) ∧ preserved σ τ.

  Lemma realize_frame c s out u :
    local_run python realizes c s out u ->
    ∃ n, ∀ i σ, linked syms σ -> capacity σ n ->
      ∃ j τ, body_run concrete (inl c) (((s.1,i),σ),s.2) out ((u,j),τ) ∧ preserved σ τ.
  Proof.
    induction 1 as [c [v e] out u H|c [v e] q w err out u H _ [n IH]|
      c [v e] f xs k w r mid out u H [n Hcall] _ [l IH]]; cbn [fst snd].
    - exists 0%nat. intros i σ _ _. exists i,σ. split; last apply preserved_refl.
      apply BodyReply. exists (Respond out). split; last done.
      by apply frame_step_product; split; first apply frame_step_product.
    - exists n. intros i σ Hlink Hspace.
      destruct (IH i σ Hlink Hspace) as (j & τ & Hrun & Hstable).
      exists j,τ. split; last done. eapply (BodyNext _ _ _ (inl q) ((w,i),σ) err); last done.
      exists (Continue q err). split; last done.
      by apply frame_step_product; split; first apply frame_step_product.
    - exists (Nat.max n l). intros i σ Hlink Hspace.
      destruct (Hcall i σ Hlink (capacity_down _ _ _ (Nat.le_max_l n l) Hspace))
        as (j & t & Hsub & Hstable).
      have Ht : linked syms t by unfold linked; rewrite (proj1 Hstable).
      have Hrest := capacity_after _ _ _ Hstable (capacity_down _ _ _ (Nat.le_max_r n l) Hspace).
      destruct (IH j t Ht Hrest) as (k' & τ & Hrun & Hafter).
      exists k',τ. split; last by eapply preserved_trans.
      eapply (BodyCall _ _ _ f xs (inl k) ((w,i),σ) r ((mid,j),t)); [|exact Hsub|exact Hrun].
      exists (Request f xs k). split; last done.
      by apply frame_step_product; split; first apply frame_step_product.
  Qed.

  Lemma realize_method k f x w out u :
    select_entry f [x] w = NativeEntry k ->
    local_entry (callbacks fallback) realizes (Some k) f [x] w out u ->
    realizes f [x] w out u.
  Proof.
    intros Hsel Hrun. apply entry_with_calls in Hrun. destruct k.
    - apply (native_echo_run refer (answer realizes) fallback) in Hrun as [-> ->].
      exists 1%nat. intros i σ Hlink Hspace.
      destruct (reserve_capacity (method_body syms Echo) NULL_loc (address_of ptr x)
        σ O eq_refl Hspace) as (a & b & hs & Hslots & _).
      destruct (resume_pair (method_body syms Echo) _ _ _ _ _ _ _ eq_refl Hslots
        (preserved_refl _)) as (τ & Hfree & Hstable).
      exists (retain x (w,i)).2, τ. split; last done.
      rewrite (call_selected low f [x] ((w,i),σ) (NativeEntry Echo) Hsel).
      apply (execute_echo choose lifted ptr syms retain fail _ _ _ _ _ _ _ Hlink).
      split; first done. split.
      + have Hp := Hretain x (w,i). destruct (retain x (w,i)) as [v j]. cbn in Hp. by subst v.
      + by exists a,b,hs.
    - apply (native_relay_run refer (answer realizes) fallback) in Hrun.
      apply called in Hrun as [n Hsub].
      exists (S n). intros i σ Hlink Hspace.
      destruct (reserve_capacity (method_body syms Relay) NULL_loc (address_of ptr x)
        σ n eq_refl Hspace) as (a & b & hs & Hslots & Hroom).
      destruct (Hsub i (entry_state σ hs) Hlink Hroom) as (j & mid & Hcall & Hmid).
      destruct (resume_pair (method_body syms Relay) _ _ _ _ _ _ _ eq_refl Hslots Hmid)
        as (τ & Hfree & Hstable).
      exists j,τ. split; last done.
      rewrite (call_selected low f [x] ((w,i),σ) (NativeEntry Relay) Hsel).
      apply (execute_relay choose lifted ptr syms retain fail _ _ _ _ _ _ _ Hlink).
      by exists a,b,hs,mid.
  Qed.

  Theorem realize_calls f xs w out u :
    call high f xs w out u -> realizes f xs w out u.
  Proof.
    apply (call_induction select_entry python (callbacks fallback) realizes).
    intros g ys v r t. unfold local_dispatch. cbn [mixed begin_body].
    destruct (select_entry g ys v) as [key|k|] eqn:Hsel.
    - intros H. destruct (realize_frame (launch python key g ys) (v,None) r t H) as [n IH].
      exists n. intros i σ Hlink Harea.
      rewrite (call_selected low g ys ((v,i),σ) (PythonFrame key) Hsel). by apply IH.
    - destruct (Harity _ _ _ _ Hsel) as [x ->]. by apply (realize_method k).
    - intros H. apply (fallback_with_calls realizes (callbacks fallback) g ys v r t) in H.
      apply (native_external_run refer (answer realizes) fallback) in H.
      exists O. intros i σ Hlink Harea. exists i,σ. split; last apply preserved_refl.
      rewrite (call_selected low g ys ((v,i),σ) OtherEntry Hsel).
      apply (unavailable_run choose lifted ptr (method_entry ptr syms)
        (method_import ptr syms retain) fail). split; last done. by split.
  Qed.

  Theorem realized_termination f xs w out u :
    stack_terminates base (Dispatching f xs []) (w,None) out u ->
    ∃ depth, ∀ i σ, linked syms σ -> capacity σ depth ->
      ∃ j τ, stack_terminates concrete (Dispatching f xs []) (((w,i),σ),None)
        out ((u,j),τ) ∧ preserved σ τ.
  Proof.
    rewrite call_termination. intros H. destruct (realize_calls _ _ _ _ _ H) as [n IH].
    exists n. intros i σ Hlink Harea.
    destruct (IH i σ Hlink Harea) as (j & τ & Hrun & Hstable).
    exists j,τ. by rewrite call_termination.
  Qed.
End Witnesses.
