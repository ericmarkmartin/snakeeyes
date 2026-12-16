From caesium Require Import notation.
From SnakeEyes.Palladium Require Import ForcedSteps.
From SnakeEyes.CAPI Require Import NativeMachine NativeFocus NativeRuns NativeStart
  NativePair NativeReturn.
From SnakeEyes.Examples.State Require Import Code.

(* Only the installed helper has a Caesium body. The nullary service
   it forwards to is an import. No data or stack slots are needed. *)
Definition forwards_nullary (fn : function) (api : addr) : Prop :=
  fn.(f_args) = [] ∧ fn.(f_local_vars) = [] ∧
  (entered_frame fn []).(rf_fn).(f_code) !! fn.(f_init) =
    Some (Return (Call (Val (fn_loc api)) [])).

Lemma handled_forwards api :
  forwards_nullary (impl_client_get_handled (fn_loc api)) api.
Proof.
  split; first done. split; first done.
  cbn [entered_frame rf_fn install subst_function f_code]. rewrite lookup_fmap. reflexivity.
Qed.

Lemma c_reduces e σ q τ : reduces e σ q τ -> unique_step c_step e σ q τ.
Proof.
  intros H next after. split.
  - intros Hstep. have He : NativeFocus.head e by exists σ,q,τ; apply H.
    destruct (focus_step [] e σ next after He Hstep) as (u & -> & Hu).
    by apply H in Hu.
  - intros [-> ->]. apply (under_context [] _ _ _ _). by apply H.
Qed.

Lemma failed_entry σ : unique_step c_step AllocFailed σ AllocFailed σ.
Proof.
  apply c_reduces. intros q τ. split; last by intros [-> ->]; constructor.
  inversion 1; subst; try done.
  match goal with H : to_rtexpr ?x = AllocFailed |- _ => destruct x; discriminate end.
Qed.

Lemma nullary_entry fn api client σ q τ :
  forwards_nullary fn api -> σ.(st_fntbl) !! client = Some fn ->
  c_step (invoke_c client []) σ q τ <->
    (q = AllocFailed ∨ q = entry_code fn []) ∧ τ = σ.
Proof.
  intros (Ha & Hl & _) Hfn.
  have Hv : Forall2 has_layout_val [] fn.(f_args).*2 by rewrite Ha; constructor.
  split.
  - intros Hstep.
    destruct (focus_step [] _ _ _ _ (head_invoke client []) Hstep) as (r & -> & Hr).
    destruct (enter_inv _ _ _ _ _ _ Hfn Hl Hr) as [[-> ->]|(ls & hs & [Hls Hhs] & -> & ->)].
    + split; [by left|done].
    + rewrite Ha in Hls. inversion Hls; subst. inversion Hhs; subst.
      split; first by right. by destruct σ.
  - intros [[-> | ->] ->].
    + apply (under_context [] _ _ _ _). by eapply failure_step.
    + have H : arguments fn [] σ [] σ.(st_heap).
      { split; [rewrite Ha|]; constructor. }
      have := enter_step _ _ _ _ _ _ Hfn Hl Hv H.
      destruct σ. apply (under_context [] _ _ _ _).
Qed.

Definition nullary_context fn := [StmtCtx ReturnCtx (entered_frame fn [])].

Lemma nullary_call fn api σ :
  forwards_nullary fn api ->
  unique_step c_step (entry_code fn []) σ
    (plug (nullary_context fn) (invoke_c api [])) σ.
Proof.
  intros (_ & _ & Hcode). apply c_reduces.
  exact (goto_code (entered_frame fn []) fn.(f_init)
    (Return (Call (Val (fn_loc api)) [])) σ Hcode).
Qed.

Lemma nullary_return fn v σ :
  unique_step c_step (plug (nullary_context fn) (of_val v)) σ (of_val v) σ.
Proof.
  intros q τ. change (c_step (closing (entered_frame fn []) v) σ q τ <-> q = of_val v ∧ τ = σ).
  rewrite closing_instruction. split.
  - intros [-> [Hfree Hft]]. cbn [entered_frame rf_locs zip] in Hfree.
    inversion Hfree; subst. by destruct σ,τ; simpl in *; simplify_eq.
  - intros [-> ->]. split; first done. split; last done.
    cbn [entered_frame rf_locs zip]. constructor.
Qed.
