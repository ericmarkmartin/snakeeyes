From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Palladium Require Import Language Lockstep Phases PhaseRuns SequentialRuns
  SequentialWP ForcedSteps ForcedWP.
From SnakeEyes.CAPI Require Import NativeMachine NativeStart.
From SnakeEyes.Examples.CFunctions Require Import NullableReader NullaryForward.

Section Forward.
  Context {W Id : Type}.
  Variable ptr : pointers Id.
  Variable api : addr.
  Variable inspect : W -> option Id.
  Local Notation m := (read_machine ptr api inspect []).
  Local Notation step := (advance m).
  Local Notation runtime := (machine_state (W * state) Id).
  Local Notation ret w := (ReadResult (inspect w)).

  Lemma reader_reduces args e σ u τ w err :
    unique_step c_step e σ u τ ->
    unique_step (advance (read_machine ptr api inspect args)) (Reading e) ((w,σ),err) (Reading u) ((w,τ),err).
  Proof. by apply helper_reduces. Qed.

  Variable client : addr.
  Variable fn : function.
  Local Notation start := (Reading (invoke_c client [])).
  Local Notation entered := (Reading (entry_code fn [])).
  Local Notation failed := (Reading AllocFailed).
  Definition nullable_job := Job m start.

  Hypothesis Hbody : forwards_nullary fn api.
  Variable σ : state.
  Hypothesis Hfn : σ.(st_fntbl) !! client = Some fn.
  Hypothesis Hapi : σ.(st_fntbl) !! api = None.

  (* The four instructions after entry are the goto, the external
     read, the C return and interpretation of the nullable value.
     The alternative at entry is Caesium's allocation failure loop. *)
  Lemma nullable_prefix w err :
    branching_prefix m start ((w,σ),err) failed entered 4 (inspect w) ((w,σ),err).
  Proof.
    constructor.
    - intros q after.
      have Hstep := nullary_entry fn api client σ AllocFailed σ Hbody Hfn.
      cbn [read_machine advance]. rewrite (reader_internal ptr api inspect [] _ σ AllocFailed σ w err q after
        ltac:(apply Hstep; by split; first left)).
      split.
      + intros (r & t & H & -> & ->).
        apply (nullary_entry fn api _ _ _ _ Hbody Hfn) in H as [[-> | ->] ->].
        * by split; first left.
        * by split; first right.
      + intros [[-> | ->] ->].
        * exists AllocFailed,σ. split; last done. apply Hstep. by split; first left.
        * exists (entry_code fn []),σ. split; last done.
          apply (nullary_entry fn api _ _ _ _ Hbody Hfn). by split; first right.
    - apply reader_reduces, failed_entry.
    - econstructor; first by apply reader_reduces, (nullary_call _ _ _ Hbody).
      econstructor; first by apply (reader_service ptr api inspect [] _ _ _ _ Hapi).
      econstructor; first by apply reader_reduces, nullary_return.
      econstructor; first by apply reader_result. constructor.
  Qed.

  Lemma nullable_run w err x after :
    job_finishes nullable_job ((w,σ),err) x after <->
      x = inspect w ∧ after = ((w,σ),err).
  Proof.
    split.
    - intros [k Hrun].
      by apply (branching_exact _ _ _ _ _ _ _ _ _ _ _ (nullable_prefix w err)) in Hrun as [_ H].
    - intros [-> ->]. exists 5%nat.
      by apply (branching_exact _ _ _ _ _ _ _ _ _ _ _ (nullable_prefix w err)).
  Qed.

  Context `{!invGS Σ, !ghost_varG Σ runtime}.
  Variable δ : gname.
  Local Notation token := (ghost_var δ (1/2) (A:=runtime)).

  Lemma nullable_wp w err Φ :
    token ((w,σ),err) -∗ (token ((w,σ),err) -∗ Φ (inspect w)) -∗
      sequential_wp m δ start Φ.
  Proof.
    iIntros "Ht H". by iApply (wp_branching m δ _ _ _ _ _ _ _ _ (nullable_prefix w err)
      with "Ht H").
  Qed.
End Forward.
