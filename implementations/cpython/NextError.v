From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Branch.
From SnakeEyes.CPython Require Import Fields TruthOps Probe Thread Indicator NextCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record next_symbols := {
  next_type : loc;
  next_get : loc;
  next_state : loc;
  next_occurred : loc;
  next_matches : loc;
  next_clear : loc;
  next_stop_cell : loc;
  next_stop_type : loc;
}.

Definition next_body env :=
  impl_PyIter_Next (next_stop_cell env) (next_type env) (next_clear env)
    (next_matches env) (next_occurred env) (next_get env).

Definition pending_test env (tmp : loc) :=
  nonnull (Call (Val (next_occurred env)) [@{expr} (use{PtrOp} (Val tmp))%E]).

Definition stop_test env (tmp : loc) :=
  Call (Val (next_matches env)) [@{expr} (use{PtrOp} (Val tmp))%E;
    (use{PtrOp} (Val (next_stop_cell env)))%E].

Definition stop_condition env tmp :=
  LogicalAnd (IntOp i32) (IntOp i32) i32 (pending_test env tmp) (stop_test env tmp).

Definition clear_on_stop {E} (is_stop : E -> bool) (err : option E) :=
  default false (is_stop <$> err).

Section Error.
  Context `{!refinedcG Σ}.
  Context {W E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable exception_type : W -> E -> loc.
  Variable is_stop : E -> bool.
  Variable release_stop : E -> W -> W -> Prop.
  Variable env : next_symbols.

  (* CPython reads the global exception class only after observing a
     pending exception. The matching helper receives that exact pointer. *)
  Definition stop_access : iProp Σ :=
    (□ ∀ w e, runtime w (Some e) -∗
      ⌜has_layout_loc (next_stop_cell env) void*⌝ ∗ ∃ q,
      next_stop_cell env ↦{q} val_of_loc (next_stop_type env) ∗
      (next_stop_cell env ↦{q} val_of_loc (next_stop_type env) -∗ runtime w (Some e)))%I.

  Definition match_stop : iProp Σ :=
    (□ ∀ w e, reads_flag (runtime w (Some e))
      (call_pair (next_matches env) (next_state env) (next_stop_type env)) (is_stop e))%I.

  Definition release_matched : iProp Σ :=
    (□ ∀ w e, ⌜is_stop e = true⌝ -∗ runtime w (Some e) -∗
      WP call_ptr (next_clear env) (next_state env)
        {{ _, ∃ after, ⌜release_stop e w after⌝ ∗ runtime after None }})%I.

  Definition next_errors : iProp Σ :=
    (thread_get runtime (next_get env) (next_state env) ∗
     indicator_access runtime exception_type (next_state env) ∗
     indicator_get runtime exception_type (next_occurred env) (next_state env) ∗
     stop_access ∗ match_stop ∗ release_matched)%I.

  Local Notation state := (next_state env).

  Lemma read_pending tmp w err :
    has_layout_loc tmp void* ->
    indicator_access runtime exception_type state -∗
    indicator_get runtime exception_type (next_occurred env) state -∗
    reads_flag (tmp ↦ val_of_loc state ∗ runtime w err) (pending_test env tmp) (present err).
  Proof.
    intros Htmp. iIntros "#Haccess #Hget !>" (Φ) "[Htmp Hw] HΦ".
    rewrite /pending_test /nonnull. iApply wp_left_operand.
    iApply (wp_call_pointer _ _ _ _ Htmp with "Htmp"). iIntros "Htmp".
    iPoseProof ("Hget" $! w err) as "#Hread".
    iApply ("Hread" with "Hw"). iIntros "Hw". destruct err as [e|].
    - iDestruct (indicator_bounds with "Haccess Hw") as "#Hb".
      iDestruct (loc_in_bounds_has_alloc_id with "Hb") as %[id Hid].
      iApply (wp_not_null with "[]"); first by iApply wp_if_precond_alloc.
      iApply ("HΦ" with "[] [$Htmp $Hw]"). iPureIntro.
      rewrite i2v_bool_Some /indicator_target /= bool_decide_true; first done.
      by intros Heq; rewrite Heq in Hid.
    - iApply (wp_not_null with "[]"); first iApply wp_if_precond_null.
      iApply ("HΦ" with "[] [$Htmp $Hw]"). iPureIntro.
      rewrite i2v_bool_Some /indicator_target /= bool_decide_false; [done|by intros H; apply H].
  Qed.

  Lemma read_match tmp w e :
    has_layout_loc tmp void* -> stop_access -∗ match_stop -∗
    reads_flag (tmp ↦ val_of_loc state ∗ runtime w (Some e)) (stop_test env tmp) (is_stop e).
  Proof.
    intros Htmp. iIntros "#Haccess #Hmatch !>" (Φ) "[Htmp Hw] HΦ".
    iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local tmp state Htmp) as "#Hlocal".
    iApply ("Hlocal" with "Htmp"). iIntros "Htmp".
    iDestruct ("Haccess" with "Hw") as "[%Hlayout Hcell]".
    iDestruct "Hcell" as (q) "[Hcell Hclose]".
    iApply (wp_deref with "Hcell"); [by right|apply val_to_of_loc|done|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Hcell". rewrite mem_cast_id_loc.
    iPoseProof ("Hmatch" $! w e) as "#Hread".
    iApply ("Hread" with "(Hclose Hcell)"). iIntros (v Hv) "Hw".
    by iApply ("HΦ" with "[] [$Htmp $Hw]").
  Qed.

  Lemma read_stop_condition tmp w err :
    has_layout_loc tmp void* -> next_errors -∗
    reads_flag (tmp ↦ val_of_loc state ∗ runtime w err)
      (stop_condition env tmp) (clear_on_stop is_stop err).
  Proof.
    intros Htmp. iIntros "(_ & #Haccess & #Hget & #Hstop & #Hmatch & _)".
    have Hflag : clear_on_stop is_stop err = (present err && clear_on_stop is_stop err)%bool
      by destruct err.
    rewrite Hflag. iApply flag_and.
    - by iApply (read_pending with "Haccess Hget").
    - iIntros "!>" (Hpresent). destruct err as [e|]; last done.
      by iApply (read_match with "Hstop Hmatch").
  Qed.
End Error.
