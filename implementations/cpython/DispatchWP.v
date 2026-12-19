From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants CallExecution.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Execution Binding StackWP ParticipantWP CallerWP.
From SnakeEyes.CAPI Require Import NativeMachine NativeRuns NativeSteps NativeStart NativeLocals
  NativeLocalsWP NativeActivation NativeWP NativePairWP NativeAvailability.
From SnakeEyes.CPython Require Import NoArgsSteps VectorServices DispatchStorage DispatchReserve
  DispatchLabels DispatchSteps DispatchResume DispatchLink DispatchLookup DispatchProbe MaskWP ReplyService ReplyCall.

From SnakeEyes.CAPI Require Export NativeContinuation.

Definition with_test {W Id Σ} (ptr : pointers Id) c
    (post : api_result Id Id -> W * state -> iProp Σ) r (u : W * state) :=
  (⌜test_ready ptr c r u.2⌝ ∗ post r u)%I.

Section Dispatch.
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

  Lemma wp_dispatch_return d x K slot w r σ φ v ks Φ :
    dispatch_layout d -> reply_link c σ -> (∀ y, lookup_slot w y ≠ Some (check_at c)) ->
    test_ready ptr c r σ -> dispatch_reply c (object x) d slot φ v σ ->
    token ((w,σ),pending r) -∗
    (∀ τ, ⌜return_change σ τ⌝ -∗ ⌜φ v τ⌝ -∗ token ((w,τ),pending r) -∗
      code (plug K (of_val (exit_value ptr r))) ks Φ) -∗
    code (plug (ds_resume c d K slot) (of_val (exit_value ptr r))) ks Φ.
  Proof.
    iIntros (Hl Hlink Hsep Htest Hreturn) "Ht Hk". destruct slot as [a|].
    - destruct (dispatcher_saved ptr c lookup_slot d x K a w r σ _ _ Hl Hreturn)
        as (mid & Hchange & Hvalid & Hprefix & Hresume).
      have Htable := return_table _ _ Hchange. unfold reply_link in Hlink. rewrite -Htable in Hlink.
      iApply (thru _ _ _ _ _ _ _ _ Hprefix with "Ht"). iIntros "Ht".
      iApply (wp_check choose python ptr launch c lookup_slot fallback δ (ds_return c d K)
        x r w mid ks Φ Hlink Hsep Hvalid (test_after _ _ _ _ _ Hchange Htest) with "Ht").
      iIntros (h Hmore Hsame) "Ht".
      destruct (Hresume _ Hmore) as (τ & Hfree & Hpost).
      iApply (wp_reduction choose python ptr launch imports fallback δ K _ _ _ _ _ _ _ _
        (close_reduction _ (exit_value ptr r) _ _ Hfree) with "Ht").
      iIntros "Ht". iApply ("Hk" with "[%] [//] Ht").
      exact (return_trans _ _ _ Hchange
        (return_trans _ _ _ (helper_change _ _ Hmore Hsame) (release_change _ _ _ Hfree))).
    - destruct Hreturn as (τ & Hfree & Hpost).
      iApply (wp_reduction choose python ptr launch imports fallback δ K _ _ _ _ _ _ _ _
        (close_reduction _ (exit_value ptr r) _ _ Hfree) with "Ht").
      iIntros "Ht". iApply ("Hk" with "[%] [//] Ht"). by eapply release_change.
  Qed.

  Theorem wp_dispatcher_with_lookup K x w σ post ks Φ :
    call_link ptr c lookup_slot σ w x -> heap_state_invariant σ.(st_heap) ->
    token ((w,σ),None) -∗
    (∀ h next, ⌜activation σ.(st_heap) h next⌝ -∗
       token ((w,entry_state σ h),None) -∗
       run entry (x,[]) (frame_reply δ (with_test ptr c (via_activation σ next post)))) -∗
    (∀ r u τ, ⌜test_ready ptr c r τ⌝ -∗ token ((u,τ),pending r) -∗ post r (u,τ) -∗
       code (plug K (of_val (exit_value ptr r))) ks Φ) -∗
    code (plug K (invoke_c address (args x))) ks Φ.
  Proof.
    iIntros (Hlink Hinv) "Ht Hcall Hk".
    have [Haddr Hservice] := routed_effect ptr c lookup_slot σ w x Hlink.
    have Hsep := λ u, dispatch_checked c lookup_slot σ u Hlink.
    destruct Hlink as (Hfn & Hlookup & Hmask & Hcheck & _).
    iApply (wp_enter_frame choose python ptr launch imports fallback δ K address
      (dispatch_body c) (args x) σ _ _ _ _ Hfn (dispatch_layout_args c (object x)) with "Ht").
    iIntros (ls locals hs Hframe) "Ht".
    destruct (dispatch_allocated _ _ _ _ _ _ Hframe) as (d & -> & -> & Hl).
    destruct (protect_dispatch c (object x) d (lookup_slot w x) _ _ Hinv Hl Hframe)
      as [Hpre _].
    iApply (thru _ _ _ _ _ _ _ _ (dispatcher_request ptr c lookup_slot w x d K σ hs _ _
      Hl (proj1 Hpre) (AtRest _ _ _ _ _)) with "Ht"). iIntros "Ht".
    iApply (wp_lookup choose python ptr launch c lookup_slot fallback δ (ds_lookup c d K)
      w x σ hs ks Φ Hlookup (frame_extends _ _ _ _ _ _ Hinv Hframe) with "Ht").
    iIntros (loaded Hload) "Ht".
    have [Hloaded _] := dispatch_after_lookup c (object x) d (lookup_slot w x) σ hs loaded
      Hload Hinv Hl Hframe.
    iApply (thru _ _ _ _ _ _ _ _ (dispatcher_selected ptr c lookup_slot w x d K σ loaded
      Hl Hloaded) with "Ht"). iIntros "Ht".
    iApply (wp_to_callback_after choose python ptr launch c lookup_slot fallback δ
      K w x _ d σ hs loaded ks Φ Hload Hmask Hinv Hl Hframe with "Ht").
    iIntros (h Hsaved) "Ht".
    iApply (wp_import choose python ptr launch imports fallback δ
      (ds_resume c d K (lookup_slot w x)) _ _
      (entry_state σ h)
      _ _ _ _ _ _ Haddr Hservice with "Ht").
    iIntros "Ht". iModIntro.
    iPoseProof ("Hcall" $! h
      (dispatch_reply c (object x) d (lookup_slot w x)) with "[//] Ht") as "Hinvoke".
    iApply "Hinvoke". iIntros (r) "H". iDestruct "H" as ([u mid]) "[Ht H]".
    iDestruct "H" as "[%Htest H]". iDestruct "H" as (φ v [Htable Hreturn]) "Hpost".
    change (st_fntbl mid = st_fntbl σ) in Htable.
    unfold reply_link in Hcheck. rewrite -Htable in Hcheck.
    iApply (wp_resume p δ _ _ (u,mid) with "Ht"). iIntros "Ht".
    iApply (wp_dispatch_return d x K (lookup_slot w x) u r mid φ v ks Φ
      Hl Hcheck (Hsep u) Htest Hreturn with "Ht").
    iIntros (τ Hchange Hφ) "Ht".
    iApply ("Hk" with "[%] Ht"); first exact (test_after _ _ _ _ _ Hchange Htest).
    iApply ("Hpost" with "[%] [//]"). by rewrite (return_table _ _ Hchange).
  Qed.

  Theorem wp_dispatcher K x w σ post ks Φ :
    dispatch_link c lookup_slot σ -> heap_state_invariant σ.(st_heap) ->
    token ((w,σ),None) -∗
    (∀ h next, ⌜activation σ.(st_heap) h next⌝ -∗
       token ((w,entry_state σ h),None) -∗
       run entry (x,[]) (frame_reply δ (with_test ptr c (via_activation σ next post)))) -∗
    (∀ r u τ, ⌜test_ready ptr c r τ⌝ -∗ token ((u,τ),pending r) -∗ post r (u,τ) -∗
       code (plug K (of_val (exit_value ptr r))) ks Φ) -∗
    code (plug K (invoke_c address (args x))) ks Φ.
  Proof.
    intros Hlink. apply wp_dispatcher_with_lookup. by apply imported_link.
  Qed.
End Dispatch.
