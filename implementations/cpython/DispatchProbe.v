From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants CallExecution.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Execution Binding StackWP ParticipantWP CallerWP.
From SnakeEyes.CAPI Require Import NativeMachine NativeRuns NativeSteps NativeStart NativeLocals
  NativeLocalsWP NativeActivation NativeWP NativeFraming NativeClosedWP NativeUnder.
From SnakeEyes.CPython Require Import NoArgsSteps VectorServices DispatchLookup.

Section Query.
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
  Local Notation body e := (body_run p (inr (Running e))).

  Lemma run_lookup K w x σ h t out after :
    lookup_run c σ (object x) (lookup_slot w x) h t ->
    body (plug K (of_val (val_of_loc (selected_slot (lookup_slot w x)))))
      ((w,entry_state σ t),None) out after ->
    body (plug K (slot_query c (object x))) ((w,entry_state σ h),None) out after.
  Proof.
    unfold lookup_run. destruct (σ.(st_fntbl) !! lookup_at c) as [f|] eqn:Hentry.
    - intros Hrun Hnext. exact (run_path_in choose python ptr launch imports fallback
        K _ _ w None _ _ out after Hrun Hnext).
    - intros -> Hnext. apply (run_service choose python ptr launch imports fallback
        K _ _ (entry_state σ h) _ _ _ _ _ _ Hentry (lookup_effect ptr c lookup_slot w x)).
      exact Hnext.
  Qed.

  Context `{!invGS Σ, !ghost_varG Σ (machine_state (W*state) Id)}.
  Variable δ : gname.
  Local Notation wp := (stack_wp p δ).
  Local Notation code e ks := (wp (Executing (inr (Running e)) ks)).
  Local Notation token := (machine_token (W:=W*state) (Id:=Id) δ).
  Implicit Types (Φ : api_result Id Id -> iProp Σ).

  (* The slot answer belongs to this receiver in the world before
     the callback. A concrete lookup may retire its own stack slots. *)
  Lemma wp_lookup K w x σ h ks Φ :
    lookup_ready c σ (object x) (lookup_slot w x) -> extends_heap σ.(st_heap) h ->
    token ((w,entry_state σ h),None) -∗
    (∀ t, ⌜t = h ∨ extends_heap h t⌝ -∗ token ((w,entry_state σ t),None) -∗
       code (plug K (of_val (val_of_loc (selected_slot (lookup_slot w x))))) ks Φ) -∗
    code (plug K (slot_query c (object x))) ks Φ.
  Proof.
    iIntros (Hready Hgrow) "Ht Hk". unfold lookup_ready in Hready.
    destruct (σ.(st_fntbl) !! lookup_at c) as [f|] eqn:Hentry.
    - iApply (wp_closed_in choose python ptr launch imports fallback δ K _ _ _ _ _ _ _
        (Hready h Hgrow) with "Ht"). iIntros (v [t ft] (Hft & -> & Hmore)) "Ht".
      change (ft = σ.(st_fntbl)) in Hft. subst ft.
      iApply ("Hk" $! t with "[] Ht"). iPureIntro. by right.
    - iApply (wp_import choose python ptr launch imports fallback δ K _ _
        (entry_state σ h) _ _ _ _ _ _ Hentry (lookup_effect ptr c lookup_slot w x) with "Ht").
      iIntros "Ht". iModIntro. iApply ("Hk" $! h with "[] Ht"). iPureIntro. by left.
  Qed.
End Query.
