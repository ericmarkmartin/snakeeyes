From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import NativeMachine NativeCells NativeAdequacy NativeTable NativeFraming NativeFrozen.
From SnakeEyes.CPython Require Import ExceptionCode Thread Raised RaiseCompletion.

Local Open Scope Z_scope.

(* The public API has just one parameter. Only the generated TLS
   getter can supply the thread argument of the internal helper. *)
Definition public_setter (api : addr) (error : loc) :=
  invoke_c api [val_of_loc error].

Definition public_link (api get set xdec dec : addr) (tls : loc) (σ : state) :=
  σ.(st_fntbl) !! api = Some (impl_PyErr_SetRaisedException (fn_loc set) (fn_loc get)) ∧
  σ.(st_fntbl) !! get = Some (impl__PyThreadState_GET tls) ∧ setter_link set xdec dec σ.

Theorem public_writes api get set xdec dec tls t error u σ base :
  val_to_loc u = Some NULL_loc ->
  has_layout_loc tls void* ->
  heap_state_loc_in_bounds tls (length (val_of_loc t)) base ->
  stack_bytes tls (val_of_loc t) 0 base.(hs_heap) ->
  public_link api get set xdec dec tls σ ->
  writes_pending (public_setter api error) σ base t error u.
Proof.
  intros Hu Hlayout Hbounds Hbytes [Hapi [Hget Hlink]] Σ G.
  iIntros "#Htable Hprev Hcell".
  iDestruct (native_entry _ _ _ Hapi with "Htable") as "#Hapi".
  iDestruct (native_entry _ _ _ Hget with "Htable") as "#Hget".
  iDestruct (frozen_loan _ _ _ Hbounds Hbytes with "Hprev") as "[Htls Hclose]".
  pose (rt := λ (_ : unit) (_ : option unit), (tls ↦ val_of_loc t)%I).
  iAssert (thread_get rt (fn_loc get) t) as "#Hthread".
  { iIntros "!>" (w err). by iApply (wp_thread_load _ _ t 1 Hlayout with "Hget"). }
  iApply (wp_set_on_current rt _ _ _ t tt None _ _ _ (val_to_of_loc error)
    with "Hapi Hthread Htls").
  iIntros "Htls". iPoseProof ("Hclose" with "Htls") as "Hprev".
  by iApply (setter_writes _ _ _ _ _ _ _ _ Hu Hlink Σ G with "Htable Hprev Hcell").
Qed.
