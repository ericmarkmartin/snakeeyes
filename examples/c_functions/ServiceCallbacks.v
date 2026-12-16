From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop NativeExamples CallStack
  Participants CallExecution NativeStack NativeStackRuns OpenExecution LocalNative LocalProjection.
From SnakeEyes.Palladium Require Import ParticipantExtension ParticipantProjection
  ParticipantRealization.
From SnakeEyes.CAPI Require Import NativeMachine NativeStart NativePair NativeHistory NativeResume
  NativeCapacity NativeFallback.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackExecution MixedWP
  CallbackProjection.

Definition service_fixed {W Aux} (v t : (W * Aux) * state) := t.1.2 = v.1.2 ∧ t.2 = v.2.
Definition service_space {W Aux} (v : (W * Aux) * state) n := capacity v.2 n.
Definition service_update {W Aux} (v : (W * Aux) * state) w := ((w : W, v.1.2),v.2).

(* The generated native participant may work with any registered
   partner whose own steps leave the method state and memory alone.
   The partner can group several services, including Python frames. *)
Section Service.
  Context {W Id Frame A B Aux : Type}.
  Local Notation world := ((W * Aux) * state)%type.
  Variable select_entry : Id -> list Id -> W -> destination Frame callback.
  Variable source : participant W Id Id Frame A B.
  Variable target : participant world Id Id Frame A B.
  Variable fallback : positional W Id Id.
  Variable ptr : pointers Id.
  Variable syms : symbols.
  Variable retain : Id -> W * Aux -> W * Aux.
  Local Notation choose := (method_select (Aux:=Aux) select_entry).
  Local Notation fail := (extended_fallback (Aux:=Aux) fallback).
  Local Notation pure := (callbacks fallback).
  Local Notation native := (methods ptr syms retain fail).
  Local Notation high := (stack_semantics (mixed select_entry source pure)).
  Local Notation low := (stack_semantics (mixed choose target native)).
  Local Notation P := (projected erase (installed syms) stable (call high)).
  Hypothesis Harity : ∀ f xs w k, select_entry f xs w = NativeEntry k -> ∃ x, xs = [x].
  Hypothesis Hretain : ∀ x w, (retain x w).1 = w.1.
  Hypothesis Hextension : participant_extension erase service_fixed source target.

  Lemma fixed_stable (v t : world) : service_fixed v t -> stable v t.
  Proof. intros [_ H]. unfold stable. rewrite H. apply preserved_refl. Qed.

  Lemma project_external_methods :
    projects_external erase (installed syms) stable select_entry source pure native.
  Proof.
    intros [k|] f xs [w σ] r [u τ] Hsel Hrun Hlink.
    - destruct (Harity _ _ _ k Hsel) as [x ->].
      apply entry_with_calls in Hrun. rewrite entry_with_calls /with_calls.
      destruct k.
      + apply (execute_echo refer (answer P) ptr syms retain fail
          f x w σ r u τ Hlink) in Hrun as [-> [-> (a & b & hs & Hslots & Hfree)]].
        split.
        * apply native_echo_run. unfold succeed, erase. cbn [fst]. by rewrite Hretain.
        * eapply returned_pair; [|exact Hslots|apply preserved_refl|exact Hfree]. done.
      + apply (execute_relay refer (answer P) ptr syms retain fail
          f x w σ r u τ Hlink) in Hrun as (a & b & hs & mid & Hslots & Hcall & Hfree).
        apply called in Hcall. destruct (Hcall Hlink) as [Hsub Hmid].
        split.
        * apply native_relay_run. by apply called.
        * eapply returned_pair; [|exact Hslots|exact Hmid|exact Hfree]. done.
    - apply fallback_with_calls in Hrun.
      apply (unavailable_run refer (answer P) ptr (method_entry ptr syms)
        (method_import ptr syms retain) fail) in Hrun as [[H _] ->].
      split; last apply preserved_refl. by rewrite fallback_with_calls /with_calls native_external_run.
  Qed.

  Theorem project_service_calls f xs v r t :
    call low f xs v r t -> installed syms v ->
    call high f xs (erase v) r (erase t) ∧ stable v t.
  Proof.
    apply (project_participants erase (installed syms) stable service_fixed
      select_entry source target pure native (stable_table syms)
      (λ a b c, preserved_trans a.2 b.2 c.2) fixed_stable Hextension project_external_methods).
  Qed.

  Corollary service_retains : retains_frame choose target ptr syms retain fail.
  Proof.
    intros x σ a b hs w r u mid Hlink Hslots Hcall.
    destruct (project_service_calls _ _ _ _ _ Hcall Hlink) as [_ Hmid].
    destruct (resume_pair (method_body syms Relay) _ _ _ _ _ _ _ eq_refl Hslots Hmid)
      as (τ & Hfree & _). by exists τ.
  Qed.

  Local Notation R := (λ f xs, realizes_effect erase (installed syms) stable service_space
    (call low f xs)).

  Lemma realize_external_methods :
    realizes_external erase (installed syms) stable service_space select_entry target pure native.
  Proof.
    intros [k|] f xs w out u Hsel Hrun.
    - destruct (Harity _ _ _ k Hsel) as [x ->].
      apply entry_with_calls in Hrun. destruct k.
      + apply (native_echo_run refer (answer R) fallback) in Hrun as [-> ->].
        exists 1%nat. intros [[v i] σ] Heq Hlink Hspace. change (v = w) in Heq. subst v.
        destruct (reserve_capacity (method_body syms Echo) NULL_loc (address_of ptr x)
          σ O eq_refl Hspace) as (a & b & hs & Hslots & _).
        destruct (resume_pair (method_body syms Echo) _ _ _ _ _ _ _ eq_refl Hslots
          (preserved_refl _)) as (τ & Hfree & Hstable).
        exists (retain x (w,i),τ). split; last by split; first apply Hretain.
        rewrite entry_with_calls. apply (execute_echo refer (answer (call low))
          ptr syms retain fail _ _ _ _ _ _ _ Hlink).
        split; first done. split; first done. by exists a,b,hs.
      + apply (native_relay_run refer (answer R) fallback) in Hrun.
        apply called in Hrun as [n Hsub].
        exists (S n). intros [[v i] σ] Heq Hlink Hspace. change (v = w) in Heq. subst v.
        destruct (reserve_capacity (method_body syms Relay) NULL_loc (address_of ptr x)
          σ n eq_refl Hspace) as (a & b & hs & Hslots & Hroom).
        destruct (Hsub ((w,i),entry_state σ hs) eq_refl Hlink Hroom)
          as ([last mid] & Hcall & Hview & Hmid).
        destruct (resume_pair (method_body syms Relay) _ _ _ _ _ _ _ eq_refl Hslots Hmid)
          as (τ & Hfree & Hstable).
        exists (last,τ). split; last done.
        rewrite entry_with_calls. apply (execute_relay refer (answer (call low))
          ptr syms retain fail _ _ _ _ _ _ _ Hlink).
        exists a,b,hs,mid. split; first done. split; last done. by apply called.
    - apply fallback_with_calls in Hrun.
      apply (native_external_run refer (answer R) fallback) in Hrun.
      exists O. intros [[v i] σ] Heq Hlink _. change (v = w) in Heq. subst v.
      exists ((u,i),σ). split; last by split; last apply preserved_refl.
      rewrite fallback_with_calls. apply (unavailable_run refer (answer (call low)) ptr
        (method_entry ptr syms) (method_import ptr syms retain) fail). by split; first split.
  Qed.

  Theorem realize_service_calls f xs w out u :
    call high f xs w out u -> R f xs w out u.
  Proof.
    apply (realize_participants erase (installed syms) stable service_space service_fixed
      service_update select_entry source target pure native (stable_table syms)
      (λ a b c, preserved_trans a.2 b.2 c.2) fixed_stable).
    - by intros.
    - intros v t n. apply capacity_after.
    - intros v n m. apply capacity_down.
    - exact Hextension.
    - exact realize_external_methods.
  Qed.
End Service.
