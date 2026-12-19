From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Lookup HookOverride
  Interop NativeExamples CallStack Participants.
From SnakeEyes.Iris Require Import Contract Ownership.
From SnakeEyes.Palladium Require Import Language Execution Binding Expression ExpressionEffects
  ExpressionMachine ExpressionTransition ExpressionHook ExpressionRelayHook StackWP
  CallerWP DeliveredCallerWP DeliveredAttributeWP FrameControl StackCallbacks StackCallbackGraph.
From SnakeEyes.CAPI Require Import NativeMachine NativeStart NativeActivation NativeFraming
  NativeUnchanged NativeReclaim.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedCallbacks MixedPrograms MixedFrames.
From SnakeEyes.CPython Require Import VectorProbeInstance DispatchRelayWP DispatchWP ProbeRelay
  ProbeProgram ProbeOwnership ProbeInstallation DeliveryHeap DeliveryTable DeliveryProgram.

Local Open Scope nat_scope.

Section Safety.
  Variable s : probe_case.
  Variable model : lookup_model hook_world nat unit.
  Variable log : list nat.
  Variable answer : api_result nat unit.
  Variable final : hook_world.
  Local Notation api := (callback_interface model).
  Local Notation p := (delivery_program s model).
  Local Notation start := (delivery_table s).
  Local Notation world := (hook_start,log).
  Local Notation out := (name_exception (λ _ : unit,7) answer).

  Hypothesis Hcase : reader_case out.
  Local Notation valid := (delivery_valid s).
  Context `{!objectsG Σ nat}.
  Variable γ : object_names.

  Definition physical_post (r : api_result nat nat) (u : observed * state) :=
    (⌜r = out ∧ u.1 = (final,log) ∧ u.2.(st_fntbl) = start.(st_fntbl) ∧
       extends_heap (reply_image s r) u.2.(st_heap)⌝ ∗
      probe_ledger γ final (exit_identity r :: probe_pins))%I.

  Context `{!invGS Σ, !ghost_varG Σ (machine_state (observed * state) nat)}.
  Variable δ : gname.
  Local Notation token := (machine_token (W:=observed*state) (Id:=nat) δ).
  Local Notation entry := (stack_call p δ).
  Local Notation checked := (with_test probe_pointers probe_sites).
  Hypothesis Hreader : reader_update (Σ:=Σ) model answer final.

  (* An arbitrary native continuation surrounds the Python reader.
     Ownership of the result or pending exception passes to that
     continuation after the temporary operands are released. *)
  Lemma wp_physical_reader h next :
    activation start.(st_heap) h next ->
    token ((world,entry_state start h),None) -∗
    probe_ledger γ hook_start (probe_pins ++ probe_operands) -∗
    run entry (11,[]) (frame_reply δ (checked (via_activation start next physical_post))).
  Proof.
    iIntros (Hact) "Ht Hroots". pose (mid := entry_state start h).
    have Hattr : effect_at (lookup_field api 2 6) (world,mid) out ((final,log),mid).
    { apply extend_exact, extend_exact, dynamic_attribute_at. exact (proj1 Hreader). }
    iApply (wp_delivered_attribute choose_entry api callback_bodies (probe_native s) setter_delivery δ
      11 [] ReaderFrame (LoadConstant 0) (LoadNameLiteral 0) 2 6 (world,mid)
      out ((final,log),mid) (delivered_to s (final,log) out next) _
      eq_refl compile_read eq_refl eq_refl eq_refl eq_refl Hattr
      (safe_reply s (final,log) out h next Hcase Hact) with "Ht").
    iMod (collect_reader _ _ _ _ Hreader with "Hroots") as "Hroots".
    iModIntro. iIntros (u (Hu & Htable & Hmore & Hresume)).
    iSplit; first by iPureIntro; exact (reply_check s out u.2 Hcase Hmore).
    iExists (keeps_base (reply_image s out)),(exit_value probe_pointers out).
    iSplitR; first done. iIntros (τ Hft Hbase). iFrame. done.
  Qed.

  Theorem wp_physical_call :
    token ((world,start),None) -∗
    probe_ledger γ hook_start (probe_pins ++ probe_operands) -∗
    run entry (13,[10;11]) (frame_reply δ (checked physical_post)).
  Proof.
    iIntros "Ht Hroots".
    iApply (wp_delivered_caller choose_entry api callback_bodies (probe_native s) setter_delivery δ
      13 10 11 CallerFrame 14 (world,start) _ eq_refl eq_refl with "Ht").
    iIntros "Ht".
    iApply (wp_dispatched_relay_with_lookup choose_entry
      (delivery_frames model) probe_pointers symbols_here probe_sites
      (probe_pick s) probe_reject δ 10 11 world start physical_post
      eq_refl (delivery_dispatch s world) valid with "Ht").
    iIntros (h next Hact) "Ht". by iApply (wp_physical_reader h next Hact with "Ht Hroots").
  Qed.
End Safety.
