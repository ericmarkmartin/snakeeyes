From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants CallExecution.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Execution Binding StackWP ParticipantWP CallerWP.
From SnakeEyes.CAPI Require Import NativeMachine NativeRuns NativeSteps NativeStart NativeLocals
  NativeLocalsWP NativeActivation NativeWP NativeFraming NativeClosedWP.
From SnakeEyes.CPython Require Import NoArgsSteps VectorServices DispatchStorage DispatchReserve
  DispatchLabels DispatchSteps MaskService MaskAdequacy.

Section Mask.
  Context {W Id Frame Native A B : Type}.
  Variable choose : Id -> list Id -> W * state -> destination Frame Native.
  Variable python : participant (W * state) Id Id Frame A B.
  Variable ptr : pointers Id.
  Variable launch : Native -> Id -> list Id -> option runtime_expr.
  Variable c : vector_sites.
  Variable lookup_slot : W -> Id -> option addr.
  Variable fallback : resolution (W * state) Id.
  Local Notation imports := (vector_service ptr c lookup_slot).
  Local Notation native := (native_with_resolver ptr launch imports fallback).
  Local Notation p := (mixed choose python native).
  Local Notation object x := (address_of ptr x).
  Local Notation args x := (vector_values (public_sites c) (object x)).
  Local Notation address := (vector_at (public_sites c)).
  Context `{!invGS Σ, !ghost_varG Σ (machine_state (W*state) Id)}.
  Variable δ : gname.
  Local Notation wp := (stack_wp p δ).
  Local Notation code e ks := (wp (Executing (inr (Running e)) ks)).
  Local Notation token := (machine_token (W:=W*state) (Id:=Id) δ).
  Local Notation thru := (wp_proceeds choose python ptr launch imports fallback δ).
  Local Notation entry := (stack_call p δ).
  Implicit Types (Φ : api_result Id Id -> iProp Σ).

  (* Both implementations leave the same scalar result. The actual
     C function may extend the heap, even on a nullary vector. *)
  Lemma wp_mask K w σ before ks Φ :
    mask_link c σ -> heap_state_invariant before ->
    token ((w,entry_state σ before),None) -∗
    (∀ current, ⌜current = before ∨ extends_heap before current⌝ -∗
       token ((w,entry_state σ current),None) -∗
       code (plug K (of_val (i2v 0 i64))) ks Φ) -∗
    code (plug K (invoke_c (mask_at c) [i2v 0 u64])) ks Φ.
  Proof.
    iIntros (Hlink Hinv) "Ht Hk". destruct Hlink as [H|H].
    - iApply (wp_import choose python ptr launch imports fallback δ K _ _
        (entry_state σ before) _ _ _ _ _ _ H (mask_effect ptr c lookup_slot w) with "Ht").
      iIntros "Ht". iModIntro. iApply ("Hk" $! before with "[] Ht"). iPureIntro. by left.
    - have Hsafe := zero_mask_safe (mask_at c) (entry_state σ before) H Hinv.
      iApply (wp_closed_in choose python ptr launch imports fallback δ K _ _ _ _ _ _ _
        Hsafe with "Ht"). iIntros (r [h ft] (Hft & -> & Hmore)) "Ht".
      change (ft = σ.(st_fntbl)) in Hft. subst ft.
      iApply ("Hk" $! h with "[] Ht"). iPureIntro. by right.
  Qed.

  Lemma wp_to_callback_after K w x slot d σ before hs ks Φ :
    (hs = before ∨ extends_heap before hs) ->
    mask_link c σ -> heap_state_invariant σ.(st_heap) -> dispatch_layout d ->
    frame_storage (dispatch_body c) (args x) σ (ds_parameters d) (ds_locals d) before ->
    token ((w,entry_state σ (function_saved d slot hs)),None) -∗
    (∀ h, ⌜activation σ.(st_heap) h (dispatch_reply c (object x) d slot)⌝ -∗
      token ((w,entry_state σ h),None) -∗ code (ds_invoke c (object x) d K slot) ks Φ) -∗
    code (ds_cut c (object x) d K slot) ks Φ.
  Proof.
    iIntros (Hload Hlink Hinv Hl Hframe) "Ht Hk".
    have [Hpre Hsaved] := dispatch_after_lookup c (object x) d slot σ before hs Hload Hinv Hl Hframe.
    destruct slot as [a|].
    - by iApply ("Hk" $! (function_saved d (Some a) hs) with "[//] Ht").
    - destruct Hpre as (_ & _ & _ & _ & Hfirst & _).
      iApply (wp_mask (ds_mask c d K) w σ _ _ _ Hlink Hfirst with "Ht").
      iIntros (current Hmore) "Ht".
      have [Hdone Hact] := protect_dispatch_after c (object x) d None σ before hs current
        Hload Hmore Hinv Hl Hframe.
      iApply (thru _ _ _ _ _ _ _ _ (dispatcher_tail ptr c lookup_slot w x d K σ hs current
        Hl Hdone) with "Ht"). iIntros "Ht".
      by iApply ("Hk" $! (count_saved d current) with "[//] Ht").
  Qed.

  Lemma wp_to_callback K w x slot d σ hs ks Φ :
    mask_link c σ -> heap_state_invariant σ.(st_heap) -> dispatch_layout d ->
    frame_storage (dispatch_body c) (args x) σ (ds_parameters d) (ds_locals d) hs ->
    token ((w,entry_state σ (function_saved d slot hs)),None) -∗
    (∀ h, ⌜activation σ.(st_heap) h (dispatch_reply c (object x) d slot)⌝ -∗
      token ((w,entry_state σ h),None) -∗ code (ds_invoke c (object x) d K slot) ks Φ) -∗
    code (ds_cut c (object x) d K slot) ks Φ.
  Proof. apply (wp_to_callback_after K w x slot d σ hs hs). by left. Qed.
End Mask.
