From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.CAPI Require Import NativeMachine NativeRuns NativeSteps NativeStart
  NativeLocals NativeStackStorage NativeActivation NativeReply NativeFraming NativeReclaim.
From SnakeEyes.CPython Require Import CheckCallFrame VectorServices ReplyLabels ReplySteps PendingFields.

(* Independently choose whether to link the checker or import its
   contract. Its only live dependency for well-formed results is
   the read of the current exception indicator. *)
Definition reply_link c σ :=
  σ.(st_fntbl) !! check_at c = None ∨
  ∃ env, σ.(st_fntbl) !! check_at c = Some (check_body env) ∧
    ck_occurred env = fn_loc (occurred_at c) ∧ σ.(st_fntbl) !! occurred_at c = None.

Definition test_bounds {Id} (ptr : pointers Id) c r σ :=
  σ.(st_fntbl) !! check_at c = None ∨
  heap_state_loc_in_bounds (tested_address ptr c r) 0 σ.(st_heap).

Definition test_ready {Id} (ptr : pointers Id) c r σ :=
  test_bounds ptr c r σ ∧ pending_ready ptr c (pending r) σ.(st_fntbl) σ.(st_heap).

Definition checker_space c σ :=
  if σ.(st_fntbl) !! check_at c is Some _ then 2%nat else 0%nat.

Lemma check_layout {Id} (ptr : pointers Id) c p r env :
  Forall2 has_layout_val (check_values c p (exit_value ptr r)) (f_args (check_body env)).*2.
Proof. destruct r; repeat constructor. Qed.

(* Any caller-selected addresses and allocation identifiers are
   permitted. Returning from the checker retires all four arguments
   and does not change the remaining heap bytes. *)
Section Linked.
  Context {W Id : Type}.
  Variable ptr : pointers Id.
  Variable c : vector_sites.
  Variable pick : W -> Id -> option addr.
  Variable w : W.
  Local Notation imports := (vector_service ptr c pick).

  Theorem checked_body K p r env σ args locals hs :
    ck_occurred env = fn_loc (occurred_at c) ->
    σ.(st_fntbl) !! occurred_at c = None ->
    heap_state_invariant σ.(st_heap) ->
    heap_state_loc_in_bounds (tested_address ptr c r) 0 σ.(st_heap) ->
    frame_storage (check_body env) (check_values c p (exit_value ptr r)) σ args locals hs ->
    ∃ h, extends_heap σ.(st_heap) h ∧ h.(hs_heap) = σ.(st_heap).(hs_heap) ∧
      proceeds imports w (pending r) (plug K (start (installed (check_body env) args locals)))
        (entry_state σ hs) (plug K (of_val (exit_value ptr r))) (entry_state σ h).
  Proof.
    intros Henv Hfn Hvalid Hbound (Hargs & Hlocal & mid & Hl & Ha).
    change (alloc_new_blocks σ.(st_heap) StackAlloc locals [] mid) in Hl. inversion Hl; subst.
    have Hfit := check_layout ptr c p r env.
    destruct (reclaim_arguments _ _ _ _ _ Hvalid Ha Hargs Hfit)
      as (Hread & out & Hfree & Hmore & Hsame).
    have Hgrow : extends_heap σ.(st_heap) hs.
    { apply (activated_extends _ _ (after_release (entered_frame (check_body env) args)) Hvalid).
      apply activate_release.
      unfold entered_frame. cbn [rf_locs]. rewrite -(app_nil_r (zip args (f_args (check_body env)).*2)).
      eapply StackPush; [constructor|exact Hargs|exact Hfit|exact Ha]. }
    have Hb := growing_bounds _ _ _ _ Hgrow Hbound.
    change (Forall2 has_layout_loc args [void*;void*;void*;void*]) in Hargs.
    inversion Hargs as [|a ? t ? H1 Ht]; subst.
    inversion Ht as [|b ? u ? _ Hu]; subst.
    inversion Hu as [|l ? v ? H3 Hv]; subst.
    inversion Hv as [|d ? ? ? _ Hd]; subst. inversion Hd; subst.
    unfold readable, check_values in Hread.
    inversion Hread as [|? ? ? ? Hthread Htail]; subst.
    inversion Htail as [|? ? ? ? _ Htail']; subst.
    inversion Htail' as [|? ? ? ? Hresult _]; subst.
    exists out. split; first done. split; first done.
    refine (reply_decide ptr c pick w env a b l d K (entry_state σ hs) r _ _
      _ H3 Hresult _).
    - destruct r; [by apply heap_loc_eq_alloc_NULL|apply heap_loc_eq_NULL_NULL].
    - refine (reply_indicator ptr c pick w env a b l d K (entry_state σ hs) r _ _
        Henv Hfn Hb H1 Hthread _).
      refine (reply_return ptr c pick w env a b l d K (entry_state σ hs) r _
        H3 Hresult _). by split.
  Qed.
End Linked.
