From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants CallExecution.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Execution Binding StackWP ParticipantWP CallerWP.
From SnakeEyes.CAPI Require Import NativeMachine NativeRuns NativeSteps NativeStart NativeLocals
  NativeLocalsWP NativeActivation NativeWP.
From SnakeEyes.CPython Require Import NoArgsSteps VectorServices DispatchStorage DispatchReserve
  DispatchLabels DispatchSteps DispatchResume DispatchLink.

(* The nested call supplies an observation of its final state. The
   continuation consumes that observation only after the C frame
   has finished processing the result and released its slots. *)
Definition via_activation {W Id Σ} (σ : state) (next : return_rule)
    (post : api_result Id Id -> W * state -> iProp Σ) r (u : W * state) :=
  (∃ φ v, ⌜u.2.(st_fntbl) = σ.(st_fntbl) ∧ next φ v u.2⌝ ∗
    (∀ τ, ⌜φ v τ⌝ -∗ post r (u.1,τ)))%I.

Section Dispatch.
  Context {W Id Frame Native A B : Type}.
  Variable choose : Id -> list Id -> W * state -> destination Frame Native.
  Variable python : participant (W * state) Id Id Frame A B.
  Variable ptr : pointers Id.
  Variable launch : Native -> Id -> list Id -> option runtime_expr.
  Variable c : vector_sites.
  Variable lookup_slot : W -> Id -> option addr.
  Variable fallback : positional W Id Id.
  Local Notation imports := (vector_service ptr c lookup_slot).
  Local Notation native := (caesium_participant ptr launch imports fallback).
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

  Theorem wp_dispatcher K x w σ post ks Φ :
    dispatch_link c lookup_slot σ -> heap_state_invariant σ.(st_heap) ->
    token ((w,σ),None) -∗
    (∀ h next, ⌜activation σ.(st_heap) h next⌝ -∗
       token ((w,entry_state σ h),None) -∗
       run entry (x,[]) (frame_reply δ (via_activation σ next post))) -∗
    (∀ r u τ, token ((u,τ),pending r) -∗ post r (u,τ) -∗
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
      as [Hpre Hsaved].
    iApply (thru _ _ _ _ _ _ _ _ (dispatcher_steps ptr c lookup_slot w x d K σ hs
      Hlookup Hmask Hl Hpre) with "Ht"). iIntros "Ht".
    iApply (wp_import choose python ptr launch imports fallback δ
      (ds_resume c d K (lookup_slot w x)) _ _
      (entry_state σ (dispatcher_heap d (lookup_slot w x) hs))
      _ _ _ _ _ _ Haddr Hservice with "Ht").
    iIntros "Ht". iModIntro.
    iPoseProof ("Hcall" $! (dispatcher_heap d (lookup_slot w x) hs)
      (dispatch_reply c (object x) d (lookup_slot w x)) with "[//] Ht") as "Hinvoke".
    iApply "Hinvoke". iIntros (r) "H". iDestruct "H" as ([u mid]) "[Ht H]".
    iDestruct "H" as (φ v [Htable Hreturn]) "Hpost".
    change (st_fntbl mid = st_fntbl σ) in Htable. rewrite -Htable in Hcheck.
    destruct (dispatcher_return ptr c lookup_slot d x K _ u r mid _ _
      Hl Hcheck (Hsep u) Hreturn) as (τ & Hsteps & _ & Hφ).
    iApply (wp_resume p δ _ _ (u,mid) with "Ht"). iIntros "Ht".
    iApply (thru _ _ _ _ _ _ _ _ Hsteps with "Ht"). iIntros "Ht".
    iApply ("Hk" with "Ht"). by iApply "Hpost".
  Qed.
End Dispatch.
