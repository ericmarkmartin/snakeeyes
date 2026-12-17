From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop NativeExamples CallStack Participants.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Execution Binding StackWP ParticipantWP CallerWP.
From SnakeEyes.CAPI Require Import NativeMachine NativeActions NativeStart NativePair NativeReturn
  NativeWP NativePairWP.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackInstructions.

Section Relay.
  Context {W Id Frame A B : Type}.
  Variable choose : Id -> list Id -> W * state -> destination Frame callback.
  Variable python : participant (W * state) Id Id Frame A B.
  Variable ptr : pointers Id.
  Variable syms : symbols.
  Variable retain : Id -> W -> W.
  Variable fallback : positional W Id Id.
  Local Notation launch := (method_entry ptr syms).
  Local Notation imports := (method_import ptr syms retain).
  Local Notation native := (methods ptr syms retain fallback).
  Local Notation p := (mixed choose python native).
  Context `{!invGS Σ, !ghost_varG Σ (machine_state (W*state) Id)}.
  Variable δ : gname.
  Local Notation token := (machine_token (W:=W*state) (Id:=Id) δ).
  Local Notation wp := (stack_wp p δ).
  Local Notation code := (method_body syms Relay).
  Local Notation frame a b := (pair_frame code a b).
  Local Notation slots x σ := (pair_storage code NULL_loc (address_of ptr x) σ).
  Local Notation enter_pair := (wp_enter_pair choose python ptr launch imports (keep_c fallback) δ).
  Local Notation reduce := (wp_reduction choose python ptr launch imports (keep_c fallback) δ []).
  Local Notation load := (wp_pointer_load choose python ptr launch imports (keep_c fallback) δ).
  Local Notation service := (wp_import choose python ptr launch imports (keep_c fallback) δ).
  Local Notation finish := (wp_free_frame choose python ptr launch imports (keep_c fallback) δ).

  (* This relay only needs its own body and the nullary call service.
     In particular the increment address may have an implementation. *)
  Lemma wp_relay_request x σ w ks Φ :
    σ.(st_fntbl) !! relay_at syms = Some code ->
    σ.(st_fntbl) !! invoke_at syms = None ->
    token ((w,σ),None) -∗
    (∀ a b hs, ⌜slots x σ a b hs⌝ -∗ token ((w,entry_state σ hs),None) -∗
       wp (Dispatching x [] (inr (returning (frame a b)) :: ks)) Φ) -∗
    wp (Executing (inr (Running
      (invoke_c (relay_at syms) (pair_values NULL_loc (address_of ptr x))))) ks) Φ.
  Proof.
    iIntros (Hfn Haddr) "Ht Hcall".
    iApply (enter_pair (relay_at syms) code NULL_loc (address_of ptr x)
      σ w ks Φ Hfn eq_refl eq_refl with "Ht").
    iIntros (a b hs Hslots) "Ht".
    pose (s := entry_state σ hs). pose (rf := frame a b).
    destruct (read_second code _ _ _ _ _ _ eq_refl Hslots) as [Hl Hb].
    iApply (reduce _ _ _ _ _ _ _ _ (relay_start syms a b s) with "Ht").
    iIntros "Ht".
    iApply (load (call_argument (invoke_at syms) (returning rf)) _ _ _ s _ _ _ _
      Hl Hb with "Ht"). iIntros "Ht".
    iApply (service (returning rf) _ _ s _ _ _ _ _ _ Haddr
      (invoke_effect ptr syms retain x w) with "Ht").
    iIntros "Ht". iModIntro. by iApply ("Hcall" $! a b hs with "[//] Ht").
  Qed.

  Lemma wp_relay_return rf r σ τ w ks Φ :
    released rf σ τ ->
    token ((w,σ),pending r) -∗
    (token ((w,τ),pending r) -∗ wp (Returning r ks) Φ) -∗
    wp (Returning r (inr (returning rf) :: ks)) Φ.
  Proof.
    iIntros (Hfree) "Ht Hk". iApply (wp_resume p δ _ _ (w,σ) with "Ht").
    iIntros "Ht". by iApply (finish rf r σ τ w _ _ Hfree with "Ht Hk").
  Qed.

  Definition via_frame rf (post : api_result Id Id -> W * state -> iProp Σ) r u :=
    (∃ τ, ⌜released rf u.2 τ⌝ ∗ post r (u.1,τ))%I.

  Theorem wp_relay_call f x w σ post :
    choose f [x] (w,σ) = NativeEntry Relay ->
    σ.(st_fntbl) !! relay_at syms = Some code ->
    σ.(st_fntbl) !! invoke_at syms = None ->
    token ((w,σ),None) -∗
    (∀ a b hs, ⌜slots x σ a b hs⌝ -∗ token ((w,entry_state σ hs),None) -∗
       run (stack_call p δ) (x,[]) (frame_reply δ (via_frame (frame a b) post))) -∗
    run (stack_call p δ) (f,[x]) (frame_reply δ post).
  Proof.
    iIntros (Hsel Hfn Haddr) "Ht Hcall". iIntros (ks Φ) "Hk".
    iApply (wp_dispatch_one p δ _ _ (w,σ) with "Ht"). iIntros "Ht".
    cbn [mixed select begin_body]. rewrite Hsel.
    iApply (wp_relay_request _ _ _ _ _ Hfn Haddr with "Ht").
    iIntros (a b hs Hslots) "Ht".
    iPoseProof ("Hcall" $! a b hs with "[//] Ht") as "Hsub".
    iApply "Hsub". iIntros (r) "H". iDestruct "H" as ([u mid]) "[Ht H]".
    iDestruct "H" as (τ Hfree) "Hpost".
    iApply (wp_relay_return _ r mid τ u _ _ Hfree with "Ht"). iIntros "Ht".
    iApply "Hk". iExists (u,τ). by iFrame.
  Qed.
End Relay.
