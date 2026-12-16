From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects CallStack.
From SnakeEyes.Palladium Require Import Language Lockstep Phases ForcedSteps.
From SnakeEyes.CAPI Require Import NativeMachine NativeFocus NativeActions.

From SnakeEyes.CAPI Require Import NativeRuns NativeRead NativeCells NativeReturn.

(* An imported, non-reentrant runtime operation receives the actual
   argument vector, may update the world, and preserves the pending
   indicator. The helper's own result is decoded only after return. *)
Inductive helper_term (R : Type) :=
  | InHelper (e : runtime_expr)
  | HelperResult (out : R).
Arguments InHelper {R} _.
Arguments HelperResult {R} _.

Lemma c_step_context K e σ q τ :
  reduces e σ q τ -> unique_step c_step (plug K e) σ (plug K q) τ.
Proof.
  intros H next after. split.
  - intros Hstep. have He : NativeFocus.head e by exists σ,q,τ; apply H.
    destruct (focus_step _ _ _ _ _ He Hstep) as (u & -> & Hu).
    by apply H in Hu as [-> ->].
  - intros [-> ->]. apply under_context. by apply H.
Qed.

Lemma helper_end rf v σ τ :
  released rf σ τ -> unique_step c_step (closing rf v) σ (of_val v) τ.
Proof.
  intros Hfree q u. rewrite closing_instruction. split; last by intros [-> ->].
  intros [-> [Hf Htable]]. split; first done.
  destruct Hfree as [H Ht]. have Heq := free_blocks_inj _ _ _ _ _ Hf H.
  by destruct u,τ; cbn in *; f_equal; congruence.
Qed.

Section Helper.
  Context {W Id R : Type}.
  Variable ptr : pointers Id.
  Variable api : addr.
  Variable encode : R -> val.
  Variable inspect : W -> R.
  Variable update : W -> W.
  Variable arguments : list val.
  Local Notation machine := (machine_state (W * state) Id).

  Definition helper_import a vs w (err : option Id) action after :=
    a = api ∧ vs = arguments ∧ action = Immediate (encode (inspect w)) err ∧ after = update w.

  Definition helper_step (code : helper_term R) (σ : machine) next (τ : machine) :=
    match code with
    | HelperResult _ => False
    | InHelper e =>
        match to_val e with
        | Some v => ∃ x, v = encode x ∧ next = HelperResult x ∧ τ = σ
        | None => ∃ u, next = InHelper u ∧
            move_c ptr helper_import (λ _ _ _ _ _,False) (Running e) σ
              (Continue (Running u) τ.2) τ.1
        end
    end.
  Definition helper_value (code : helper_term R) :=
    match code with InHelper _ => None | HelperResult x => Some x end.

  Lemma helper_laws : LanguageMixin HelperResult helper_value (quiet helper_step).
  Proof.
    constructor; first done.
    - by intros [e|x] v [= ->].
    - by intros [e|x] σ κ q τ forks (_ & _ & H).
  Qed.
  Definition helper_machine := Sequential HelperResult helper_value helper_step helper_laws.

  Lemma helper_internal e σ q τ w err next after :
    c_step e σ q τ ->
    helper_step (InHelper e) ((w,σ),err) next after <->
      ∃ u t, c_step e σ u t ∧ next = InHelper u ∧ after = ((w,t),err).
  Proof.
    intros Hstep. destruct after as [[v ρ] pending'].
    rewrite /helper_step (outside_value _ _ _ _ Hstep). cbn [fst snd].
    split.
    - intros (u & -> & Hmove).
      apply (internal_action _ _ _ _ _ _ _ _ _ _ _ Hstep) in Hmove as
        (r & t & H & [= -> ->] & [= -> ->]). by exists r,t.
    - intros (u & t & H & -> & [= -> -> ->]). exists u. split; last by constructor. done.
  Qed.

  Lemma helper_service K w σ err :
    σ.(st_fntbl) !! api = None ->
    unique_step helper_step (InHelper (plug K (invoke_c api arguments))) ((w,σ),err)
      (InHelper (plug K (of_val (encode (inspect w))))) ((update w,σ),err).
  Proof.
    intros Hapi next [[v τ] err']. rewrite /helper_step call_nonvalue. cbn [fst snd].
    split.
    - intros (q & -> & Hmove).
      apply (imported_action _ _ _ _ _ _ _ _ _ _ _ Hapi) in Hmove as
        (s & u & [_ [_ [-> ->]]] & [= -> ->] & [= -> ->]). done.
    - intros [-> [= -> -> ->]]. eexists. split; first reflexivity. by apply Imported.
  Qed.

  Hypothesis encode_inj : ∀ x y, encode x = encode y -> x = y.
  Lemma helper_result x σ :
    unique_step helper_step (InHelper (of_val (encode x))) σ (HelperResult x) σ.
  Proof.
    intros next after. split.
    - intros (y & H & -> & ->). apply encode_inj in H. by subst.
    - intros [-> ->]. by exists x.
  Qed.

  Lemma helper_reduces e σ u τ w err :
    unique_step c_step e σ u τ ->
    unique_step (advance helper_machine) (InHelper e) ((w,σ),err) (InHelper u) ((w,τ),err).
  Proof.
    intros Hstep q after.
    cbn [helper_machine advance]. rewrite (helper_internal e σ u τ w err q after ltac:(by apply Hstep)).
    split.
    - intros (r & t & H & -> & ->). by apply Hstep in H as [-> ->].
    - intros [-> ->]. exists u,τ. by split; first apply Hstep.
  Qed.

  Lemma helper_load receiver K l σ w err :
    has_layout_loc l (ot_layout PtrOp) ->
    stack_bytes l (val_of_loc receiver) 0 σ.(st_heap).(hs_heap) ->
    forced helper_machine 2 (InHelper (plug K (read_pointer Na1Ord l))) ((w,σ),err)
      (InHelper (plug K (of_val (val_of_loc receiver)))) ((w,σ),err).
  Proof.
    intros Hl Hb. econstructor.
    - apply helper_reduces, c_step_context. exact (read_pointer_first l receiver 0 σ Hl Hb).
    - econstructor.
      + apply helper_reduces, c_step_context. exact (read_pointer_second l receiver 0
          (heap_fmap (heap_upd l (val_of_loc receiver) take_read) σ) Hl
          (bytes_read _ _ _ _ Hb)).
      + destruct σ as [[h alloc] table]. unfold heap_fmap.
        cbn [st_heap hs_heap hs_allocs st_fntbl]. rewrite (bytes_restore _ _ _ _ Hb).
        constructor.
  Qed.
End Helper.
