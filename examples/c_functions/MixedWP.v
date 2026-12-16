From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop NativeExamples CallStack Participants
  CallExecution ParticipantRuns.
From SnakeEyes.Iris Require Import Contract Effects Methods ItemCalls Interop.
From SnakeEyes.Palladium Require Import Language Execution Binding StackWP ParticipantWP StackLink.
From SnakeEyes.CAPI Require Import NativeMachine NativeActions NativeStart NativePair NativeReturn
  NativeWP NativePairWP.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackInstructions CallbackExecution.

Section Methods.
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
  Local Notation m := (stack_semantics p).
  Local Notation code k := (method_body syms k).
  Context `{!invGS Σ, !ghost_varG Σ (machine_state (W*state) Id)}.
  Variable δ : gname.
  Variable runtime : W * state -> option Id -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Local Notation shared := (physical δ runtime).
  Local Notation spec := (call_spec m shared hold (stack_call p δ)).
  Local Notation body k := (body_spec m shared hold k (stack_body p δ k)).
  Local Notation enter_pair := (wp_enter_pair choose python ptr launch imports fallback δ).
  Local Notation reduce := (wp_reduction choose python ptr launch imports fallback δ []).
  Local Notation load := (wp_pointer_load choose python ptr launch imports fallback δ).
  Local Notation service := (wp_import choose python ptr launch imports fallback δ).
  Local Notation finish := (wp_free_frame choose python ptr launch imports fallback δ).
  Hypothesis Hunary : ∀ f xs w k, choose f xs w = NativeEntry k -> ∃ x, xs = [x].

  (* This proof uses the native heap for stack storage only. Runtime
     resources depend on the table and the abstract object store.
     The machine token continues to track all actual heap changes. *)
  Definition method_table :=
    (□ ∀ w σ err, runtime (w,σ) err -∗ ⌜linked syms σ⌝ ∗
      (∀ τ, ⌜τ.(st_fntbl) = σ.(st_fntbl)⌝ -∗ runtime (w,τ) err))%I.

  Definition retain_import :=
    (□ ∀ x w σ, hold x -∗ runtime (w,σ) None ==∗
      hold x ∗ hold x ∗ runtime (retain x w,σ) None)%I.

  Theorem wp_generated_echo :
    method_table -∗ retain_import -∗ body (NativeEntry Echo).
  Proof.
    iIntros "#Htable #Hinc !>" (f xs [w σ] Hsel) "Hf Hxs [Ht Hr]".
    destruct (Hunary _ _ _ _ Hsel) as [x ->].
    iEval (rewrite /positional_refs big_sepL_singleton) in "Hxs".
    iDestruct ("Htable" with "Hr") as "[%Hlink Hr]".
    iIntros (ks Φ) "Hreturn".
    iApply (enter_pair (echo_at syms) (code Echo) NULL_loc (address_of ptr x)
      σ w ks Φ (proj1 Hlink Echo) eq_refl eq_refl with "Ht").
    iIntros (a b hs Hslots) "Ht".
    pose (s := entry_state σ hs). pose (rf := pair_frame (code Echo) a b).
    iSpecialize ("Hr" $! s with "[//]").
    destruct (read_second (code Echo) _ _ _ _ _ _ eq_refl Hslots) as [Hl Hb].
    iApply (reduce _ _ _ _ _ _ _ _ (echo_start syms a b s) with "Ht").
    iIntros "Ht".
    iApply (load (call_argument (increment_at syms) (ignoring rf b)) _ _ _ s _ _ _ _
      Hl Hb with "Ht"). iIntros "Ht".
    iApply (service (ignoring rf b) _ _ s _ _ _ _ _ _ (proj1 (proj2 Hlink))
      (retain_effect ptr syms retain x w) with "Ht").
    iIntros "Ht". iMod ("Hinc" with "Hxs Hr") as "(Hx & Hnew & Hr)". iModIntro.
    iApply (reduce _ _ _ _ _ _ _ _ (echo_reload syms a b s) with "Ht").
    iIntros "Ht".
    iApply (load (returning rf) _ _ _ s _ _ _ _ Hl Hb with "Ht"). iIntros "Ht".
    destruct (release_pair (code Echo) _ _ _ _ _ _ eq_refl Hslots) as (τ & Hfree & _).
    iApply (finish rf (Returned x) s τ _ _ _ Hfree with "Ht"). iIntros "Ht".
    iDestruct ("Htable" with "Hr") as "[_ Hr]".
    iSpecialize ("Hr" $! τ with "[%]"); first exact (proj2 Hfree).
    iApply "Hreturn". iExists (retain x w,τ). iSplit.
    { iPureIntro. apply (execute_echo choose python ptr syms retain fallback _ _ _ _ _ _ _ Hlink).
      split; first done. split; first done. by exists a,b,hs. }
    rewrite /positional_refs big_sepL_singleton. by iFrame.
  Qed.

  (* Nested code can modify C memory. The caller needs its two
     automatic variables to remain releasable, on both exits. *)
  Definition retains_frame :=
    ∀ x σ a b hs w r u mid, linked syms σ ->
      pair_storage (code Relay) NULL_loc (address_of ptr x) σ a b hs ->
      call m x [] (w,entry_state σ hs) r (u,mid) ->
      ∃ τ, released (pair_frame (code Relay) a b) mid τ.

  Theorem wp_generated_relay :
    retains_frame -> method_table -∗ spec -∗ body (NativeEntry Relay).
  Proof.
    iIntros (Hretains) "#Htable #Hlink !>". iIntros (f xs [w σ] Hsel) "Hf Hxs [Ht Hr]".
    destruct (Hunary _ _ _ _ Hsel) as [x ->].
    iEval (rewrite /positional_refs big_sepL_singleton) in "Hxs".
    iDestruct ("Htable" with "Hr") as "[%Hcode Hr]".
    iIntros (ks Φ) "Hreturn".
    iApply (enter_pair (relay_at syms) (code Relay) NULL_loc (address_of ptr x)
      σ w ks Φ (proj1 Hcode Relay) eq_refl eq_refl with "Ht").
    iIntros (a b hs Hslots) "Ht".
    pose (s := entry_state σ hs). pose (rf := pair_frame (code Relay) a b).
    iSpecialize ("Hr" $! s with "[//]").
    destruct (read_second (code Relay) _ _ _ _ _ _ eq_refl Hslots) as [Hl Hb].
    iApply (reduce _ _ _ _ _ _ _ _ (relay_start syms a b s) with "Ht").
    iIntros "Ht".
    iApply (load (call_argument (invoke_at syms) (returning rf)) _ _ _ s _ _ _ _
      Hl Hb with "Ht"). iIntros "Ht".
    iApply (service (returning rf) _ _ s _ _ _ _ _ _ (proj2 (proj2 Hcode))
      (invoke_effect ptr syms retain x w) with "Ht").
    iIntros "Ht". iModIntro.
    iPoseProof ("Hlink" $! x [] (w,s) with "Hxs [] [$Ht $Hr]") as "Hcall".
    { by rewrite /positional_refs big_sepL_nil. }
    iApply ("Hcall" $! (inr (returning rf) :: ks) Φ).
    iIntros (r) "H".
    iDestruct "H" as ([u mid] Hrun) "((Hx & _ & Hout) & Ht & Hr)".
    destruct (Hretains _ _ _ _ _ _ _ _ _ Hcode Hslots Hrun) as [τ Hfree].
    iApply (wp_resume p δ _ _ (u,mid) with "Ht"). iIntros "Ht".
    iApply (finish rf r mid τ u _ _ Hfree with "Ht"). iIntros "Ht".
    iDestruct ("Htable" with "Hr") as "[_ Hr]".
    iSpecialize ("Hr" $! τ with "[%]"); first exact (proj2 Hfree).
    iApply "Hreturn". iExists (u,τ). iSplit.
    { iPureIntro. apply (execute_relay choose python ptr syms retain fallback _ _ _ _ _ _ _ Hcode).
      by exists a,b,hs,mid. }
    rewrite /positional_refs big_sepL_singleton. by iFrame.
  Qed.

  Theorem link_generated_methods :
    retains_frame ->
    method_table -∗ retain_import -∗
    (□ ∀ key, spec -∗ body (PythonFrame key)) -∗
    body OtherEntry -∗ spec.
  Proof.
    iIntros (Hretains) "#Htable #Hinc #Hpython #Hother".
    iApply (link_stack p δ m runtime hold); first done.
    iIntros "!>" ([key|[|]|]) "#Hlink".
    - by iApply "Hpython".
    - by iApply (wp_generated_echo with "Htable Hinc").
    - by iApply (wp_generated_relay with "Htable Hlink").
    - done.
  Qed.
End Methods.
