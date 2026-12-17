From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants CallExecution.
From SnakeEyes.CAPI Require Import NativeMachine NativeRuns NativeSteps NativeStart NativeLocals
  NativeLocalsWP NativeActivation.
From SnakeEyes.CPython Require Import NoArgsSteps VectorServices DispatchStorage DispatchReserve
  DispatchLabels DispatchSteps DispatchResume MaskService MaskCall.

(* The import policy may choose a target in the current world.
   A completed Python callback may change this choice. The C code
   table of the running program stays installed across reentry. *)
Definition dispatch_link {W Id} c (lookup_slot : W -> Id -> option addr) (σ : state) :=
  σ.(st_fntbl) !! vector_at (public_sites c) = Some (dispatch_body c) ∧
  σ.(st_fntbl) !! lookup_at c = None ∧ mask_link c σ ∧
  σ.(st_fntbl) !! check_at c = None ∧ σ.(st_fntbl) !! fallback_at c = None ∧
  ∀ w x a, lookup_slot w x = Some a ->
    σ.(st_fntbl) !! a = None ∧ a ≠ check_at c.

Lemma routed_effect {W Id} ptr c (lookup_slot : W -> Id -> option addr) σ w x :
  dispatch_link c lookup_slot σ ->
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

Lemma dispatch_checked {W Id} c (lookup_slot : W -> Id -> option addr) σ w :
  dispatch_link c lookup_slot σ -> ∀ y, lookup_slot w y ≠ Some (check_at c).
Proof. intros (_ & _ & _ & _ & _ & Hfast) y Heq. by apply (proj2 (Hfast _ _ _ Heq)). Qed.

Section Invocation.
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
  Local Notation body e := (body_run p (inr (Running e))).
  Local Notation thru := (proceeds_run choose python ptr launch imports fallback).

  (* A terminating nested invocation is plugged into any enclosing
     evaluation context. It must account for the saved result local
     on the direct route, and for the return on either route. *)
  Theorem run_dispatch K x w σ d hs current r u mid φ v :
    dispatch_link c lookup_slot σ -> heap_state_invariant σ.(st_heap) ->
    dispatch_layout d ->
    frame_storage (dispatch_body c) (args x) σ (ds_parameters d) (ds_locals d) hs ->
    mask_run c σ (lookup_slot w x) (function_saved d (lookup_slot w x) hs) current ->
    call (stack_semantics p) x []
      (w,entry_state σ (callback_heap d (lookup_slot w x) current)) r (u,mid) ->
    mid.(st_fntbl) = σ.(st_fntbl) ->
    dispatch_reply c (object x) d (lookup_slot w x) φ v mid ->
    ∃ τ, τ.(st_fntbl) = σ.(st_fntbl) ∧ φ v τ ∧
      ∀ out after, body (plug K (of_val (exit_value ptr r))) ((u,τ),pending r) out after ->
      body (plug K (invoke_c address (args x))) ((w,σ),None) out after.
  Proof.
    intros Hlink Hinv Hl Hframe HmaskRun Hcall Htable Hreturn.
    have [Haddr Hservice] := routed_effect ptr c lookup_slot σ w x Hlink.
    have Hsep := dispatch_checked c lookup_slot σ u Hlink.
    destruct Hlink as (Hfn & Hlookup & Hmask & Hcheck & _).
    rewrite -Htable in Hcheck.
    destruct (dispatcher_return ptr c lookup_slot d x K _ u r mid _ _ Hl Hcheck Hsep Hreturn)
      as (τ & Hresume & Hτ & Hpost).
    exists τ. split; first congruence. split; first done.
    intros out after Hafter.
    destruct (protect_dispatch c (object x) d (lookup_slot w x) _ _ Hinv Hl Hframe) as [Hpre _].
    have [Hdone _] := masked_frame c σ (object x) d (lookup_slot w x) hs current
      Hmask HmaskRun Hinv Hl Hframe.
    apply (enter_frame_run choose python ptr launch imports fallback K address (dispatch_body c)
      (args x) σ _ _ _ _ _ _ _ Hfn (dispatch_layout_args c (object x)) Hframe).
    apply (thru _ _ _ _ _ _ _ _ (dispatcher_cut ptr c lookup_slot w x d K σ hs
      Hlookup Hl Hpre)).
    apply (from_cut choose python ptr launch c lookup_slot fallback K w x _ d _ _ _
      out after Hmask HmaskRun Hl Hdone).
    apply (run_service choose python ptr launch imports fallback
      (ds_resume c d K (lookup_slot w x)) _ _
      (entry_state σ (callback_heap d (lookup_slot w x) current))
      _ _ _ _ _ _ Haddr Hservice).
    exists r,(u,mid). split; first done. by apply (thru _ _ _ _ _ _ _ _ Hresume).
  Qed.
End Invocation.
