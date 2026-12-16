From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects Lookup HookOverride
  Interop NativeExamples CallStack Participants CallExecution.
From SnakeEyes.Iris Require Import Contract Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding ExpressionProduct FrameControl FrameBody
  StackWP StackGraph StackProgram StackCallbacks StackCallbackGraph.
From SnakeEyes.CAPI Require Import NativeMachine NativeStart NativePair NativeFallback.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedCallbacks MixedWP MixedFrames.

Local Open Scope nat_scope.

Section Link.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable model : lookup_model hook_world nat unit.
  Local Notation python := (frame_participant (callback_interface model) callback_bodies).
  Local Notation native := (c_callbacks ptr syms).
  Local Notation fallback := (reject_call (W:=observed) 7).
  Local Notation launch := (method_entry ptr syms).
  Local Notation imports := (method_import ptr syms record_retain).
  Local Notation p := (mixed_program ptr syms model).
  Local Notation m := (stack_semantics p).

  Lemma run_unregistered f xs w σ r u τ :
    enter m OtherEntry f xs (w,σ) r (u,τ) <->
    fallback f xs w r u ∧ τ = σ.
  Proof. apply (unavailable_run choose_entry python ptr launch imports fallback). Qed.

  (* For this registry a zero-argument call enters the reader or the
     error path. Both preserve the entire native state. In particular
     neither can invalidate the saved C parameter slots. *)
  Lemma reader_preserves_c x w σ r u τ :
    call m x [] (w,σ) r (u,τ) -> τ = σ.
  Proof.
    destruct w as [v log].
    change (enter m (callback_route x [] v) x [] ((v,log),σ) r (u,τ) -> τ = σ).
    destruct (callback_route x [] v) as [[|]|k|] eqn:Hroute.
    - by apply callback_caller in Hroute as (f & y & He).
    - apply callback_reader in Hroute as [_ ->].
      by intros H; apply mixed_reader in H as [_ ->].
    - by apply callback_arity in Hroute as [y He].
    - by intros H; apply run_unregistered in H as [_ ->].
  Qed.

  Lemma preserves_parameter_slots :
    retains_frame choose_entry python ptr syms record_retain fallback.
  Proof.
    intros x σ a b hs w r u mid Hlink Hslots Hcall.
    apply reader_preserves_c in Hcall as ->.
    destruct (release_pair (method_body syms Relay) _ _ _ _ _ _ eq_refl Hslots)
      as (τ & Hfree & _). by exists τ.
  Qed.

  Context `{!objectsG Σ nat}.
  Variable γ : object_names.
  Local Notation extra := (mixed_resources syms γ).
  Local Notation core := (graph_runtime object_graph γ id extra).

  Lemma static_table : ⊢ method_table syms core.
  Proof.
    iIntros "!>" (w σ err) "[Hs [Hrest %Hlink]]".
    iSplit; first done. iIntros (τ Htable).
    iFrame "Hs Hrest". iPureIntro. change (linked syms σ) in Hlink.
    change (linked syms τ). unfold linked. by rewrite Htable.
  Qed.

  Lemma increment_root : ⊢ retain_import record_retain core (root γ).
  Proof.
    iIntros "!>" (x w σ) "Hx [Hstate Hex]".
    iDestruct "Hstate" as (rs) "[Hs _]".
    iMod (root_duplicate with "Hs Hx") as "(Hs & Hx & Hy)".
    iModIntro. iFrame "Hx Hy Hex". iExists _. by iFrame.
  Qed.

  Context `{!invGS Σ, !ghost_varG Σ (machine_state (observed * state) nat)}.
  Variable δ : gname.
  Local Notation shared := (physical δ core).

  Lemma unsupported_method :
    ⊢ body_spec m shared (root γ) OtherEntry (stack_body p δ OtherEntry).
  Proof.
    iApply (wp_unavailable choose_entry python ptr launch imports fallback δ core (root γ)).
    iApply (graph_fallback γ object_graph extra m
      (λ f xs, extend_effect (fallback f xs)) δ 7).
    - intros f xs [w σ] r [u τ] _. unfold extend_effect, reject_call. cbn [fst snd]. naive_solver.
    - intros f xs [w σ] _. by apply run_unregistered.
    - intros [[world log] σ]. by destruct world as [[] es]; exists hook_object.
    - by iIntros (w) "H"; iModIntro.
  Qed.

  Theorem mixed_calls expected final :
    reader_update (Σ:=Σ) model expected final ->
    ⊢ call_spec m shared (root γ) (stack_call p δ).
  Proof.
    intros Hupdate.
    iApply (link_generated_methods choose_entry python ptr syms record_retain fallback δ core (root γ)).
    - intros f xs w k. apply callback_arity.
    - apply preserves_parameter_slots.
    - iApply static_table.
    - iApply increment_root.
    - iIntros "!>" (key) "Hcalls".
      iApply (python_frame_open (callback_interface model) callback_bodies native m γ
        object_graph extra key δ with "Hcalls").
      intros f xs w Hsel. by apply (mixed_frame_ready ptr syms model expected final Hupdate).
    - iApply unsupported_method.
  Qed.
End Link.
