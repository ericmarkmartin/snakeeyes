From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants CallExecution.
From SnakeEyes.CAPI Require Import NativeMachine NativeRuns NativeSteps NativeStart NativeLocals
  NativeLocalsWP NativeActivation NativeFraming NativeCapacity NativeAvailability.
From SnakeEyes.CPython Require Import NoArgsSteps VectorServices DispatchStorage DispatchReserve
  DispatchLabels DispatchSteps DispatchResume ReplyService MaskService MaskCall DispatchLookup DispatchProbe.

(* The import policy may choose a target in the current world.
   A completed Python callback may change this choice. The C code
   table of the running program stays installed across reentry. *)
Definition dispatch_link_with {W Id} c (lookup_slot : W -> Id -> option addr)
    (σ : state) (ready : Prop) :=
  σ.(st_fntbl) !! vector_at (public_sites c) = Some (dispatch_body c) ∧
  ready ∧ mask_link c σ ∧
  reply_link c σ ∧ σ.(st_fntbl) !! fallback_at c = None ∧
  ∀ w x a, lookup_slot w x = Some a ->
    σ.(st_fntbl) !! a = None ∧ a ≠ check_at c.

Definition dispatch_link {W Id} c (lookup_slot : W -> Id -> option addr) σ :=
  dispatch_link_with c lookup_slot σ (σ.(st_fntbl) !! lookup_at c = None).

(* For an installed lookup, require the image only for the actual
   receiver and the route selected in the current world. *)
Definition call_link {W Id} (ptr : pointers Id) c (lookup_slot : W -> Id -> option addr) σ w x :=
  dispatch_link_with c lookup_slot σ
    (lookup_ready c σ (address_of ptr x) (lookup_slot w x)).

Lemma imported_link {W Id} (ptr : pointers Id) c (lookup_slot : W -> Id -> option addr) σ w x :
  dispatch_link c lookup_slot σ -> call_link ptr c lookup_slot σ w x.
Proof.
  intros [Hfn [Hlookup Hrest]]. split; first done. split; last done.
  by rewrite /lookup_ready Hlookup.
Qed.

Lemma routed_effect {W Id} {ready : Prop} ptr c (lookup_slot : W -> Id -> option addr) σ w x :
  dispatch_link_with c lookup_slot σ ready ->
  let slot := lookup_slot w x in
  σ.(st_fntbl) !! ds_destination c slot = None ∧
  serves (vector_service ptr c lookup_slot) (ds_destination c slot)
    (ds_values_at c (address_of ptr x) slot) w None (Invoke x []) w.
Proof.
  intros (_ & _ & _ & _ & Hslow & Hfast). cbn zeta.
  destruct (lookup_slot w x) as [a|] eqn:Hslot.
  - destruct (Hfast _ _ _ Hslot) as [Hfn Hne]. split; first done. by apply fast_effect.
  - split; first done. by apply slow_effect.
Qed.

Lemma dispatch_checked {W Id} {ready : Prop} c (lookup_slot : W -> Id -> option addr) σ w :
  dispatch_link_with c lookup_slot σ ready -> ∀ y, lookup_slot w y ≠ Some (check_at c).
Proof. intros (_ & _ & _ & _ & _ & Hfast) y Heq. by apply (proj2 (Hfast _ _ _ Heq)). Qed.

Section Invocation.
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
  Local Notation body e := (body_run p (inr (Running e))).
  Local Notation thru := (proceeds_run choose python ptr launch imports fallback).

  (* A terminating nested invocation is plugged into any enclosing
     evaluation context. It must account for the saved result local
     on the direct route, and for the return on either route. *)
  Theorem run_dispatch_with_lookup K x w σ d hs loaded current r u mid φ v :
    call_link ptr c lookup_slot σ w x -> heap_state_invariant σ.(st_heap) ->
    dispatch_layout d ->
    frame_storage (dispatch_body c) (args x) σ (ds_parameters d) (ds_locals d) hs ->
    lookup_run c σ (object x) (lookup_slot w x) hs loaded ->
    mask_run c σ (lookup_slot w x) (function_saved d (lookup_slot w x) loaded) current ->
    call (stack_semantics p) x []
      (w,entry_state σ (callback_heap d (lookup_slot w x) current)) r (u,mid) ->
    mid.(st_fntbl) = σ.(st_fntbl) ->
    test_ready ptr c r mid -> capacity mid (checker_space c mid) ->
    dispatch_reply c (object x) d (lookup_slot w x) φ v mid ->
    ∃ τ, return_change mid τ ∧ φ v τ ∧
      ∀ out after, body (plug K (of_val (exit_value ptr r))) ((u,τ),pending r) out after ->
      body (plug K (invoke_c address (args x))) ((w,σ),None) out after.
  Proof.
    intros Hlink Hinv Hl Hframe Hquery HmaskRun Hcall Htable Htest Hroom Hreturn.
    have [Haddr Hservice] := routed_effect ptr c lookup_slot σ w x Hlink.
    have Hsep := dispatch_checked c lookup_slot σ u Hlink.
    destruct Hlink as (Hfn & Hlookup & Hmask & Hcheck & _).
    unfold reply_link in Hcheck. rewrite -Htable in Hcheck.
    destruct (run_dispatch_return choose python ptr launch c lookup_slot fallback
      d x K (lookup_slot w x) u r mid φ v Hl Hcheck Hsep Htest Hroom Hreturn)
      as (τ & Hτ & Hpost & Hresume).
    exists τ. split; first done. split; first done. intros out after Hafter.
    destruct (protect_dispatch c (object x) d (lookup_slot w x) _ _ Hinv Hl Hframe) as [Hpre _].
    have Hload := lookup_completion _ _ _ _ _ _ Hlookup Hquery
      (frame_extends _ _ _ _ _ _ Hinv Hframe).
    have [Hloaded _] := dispatch_after_lookup c (object x) d (lookup_slot w x)
      σ hs loaded Hload Hinv Hl Hframe.
    have [Hdone _] := masked_after_lookup c σ (object x) d (lookup_slot w x) hs loaded
      current Hload Hmask HmaskRun Hinv Hl Hframe.
    apply (enter_frame_run choose python ptr launch imports fallback K address (dispatch_body c)
      (args x) σ _ _ _ _ _ _ _ Hfn (dispatch_layout_args c (object x)) Hframe).
    apply (thru _ _ _ _ _ _ _ _ (dispatcher_request ptr c lookup_slot w x d K σ hs _ _
      Hl (proj1 Hpre) (AtRest _ _ _ _ _))).
    apply (run_lookup choose python ptr launch c lookup_slot fallback
      (ds_lookup c d K) w x σ hs loaded out after Hquery).
    apply (thru _ _ _ _ _ _ _ _ (dispatcher_selected ptr c lookup_slot w x d K σ loaded
      Hl Hloaded)).
    apply (from_cut choose python ptr launch c lookup_slot fallback K w x _ d _ _ _
      out after Hmask HmaskRun Hl Hdone).
    apply (run_service choose python ptr launch imports fallback
      (ds_resume c d K (lookup_slot w x)) _ _
      (entry_state σ (callback_heap d (lookup_slot w x) current))
      _ _ _ _ _ _ Haddr Hservice).
    exists r,(u,mid). split; first done. by apply Hresume.
  Qed.

  Theorem run_dispatch K x w σ d hs current r u mid φ v :
    dispatch_link c lookup_slot σ -> heap_state_invariant σ.(st_heap) ->
    dispatch_layout d ->
    frame_storage (dispatch_body c) (args x) σ (ds_parameters d) (ds_locals d) hs ->
    mask_run c σ (lookup_slot w x) (function_saved d (lookup_slot w x) hs) current ->
    call (stack_semantics p) x []
      (w,entry_state σ (callback_heap d (lookup_slot w x) current)) r (u,mid) ->
    mid.(st_fntbl) = σ.(st_fntbl) ->
    test_ready ptr c r mid -> capacity mid (checker_space c mid) ->
    dispatch_reply c (object x) d (lookup_slot w x) φ v mid ->
    ∃ τ, return_change mid τ ∧ φ v τ ∧
      ∀ out after, body (plug K (of_val (exit_value ptr r))) ((u,τ),pending r) out after ->
      body (plug K (invoke_c address (args x))) ((w,σ),None) out after.
  Proof.
    intros Hlink Hinv Hl Hframe.
    apply (run_dispatch_with_lookup K x w σ d hs hs current r u mid φ v);
      [by apply imported_link|done|done|done|].
    by rewrite /lookup_run (proj1 (proj2 Hlink)).
  Qed.
End Invocation.
