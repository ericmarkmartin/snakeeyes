From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Length SequenceStorage.
From SnakeEyes.Iris Require Import Contract Ownership Reference SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Sequences ReturnObject
  FrameLink FixedFrame ProjectionRoots SequenceImport.

Definition measure_output : code hook := ReturnLength 0.
Definition measure_cost {Id} (r : api_result Id Id) :=
  match r with Returned _ => 1 | Raised _ => 0 end.

Section Measure.
  Context `{Countable Id}.
  Variable limit : Z.
  Variable fault : Id.
  Local Notation model := (sequence_model limit fault).
  Implicit Types (w : sequence_state Id) (r : api_result Id Id).

  (* The object result itself can be exceptional. Otherwise the
     receiving frame reads the current method of that object. *)
  Definition measured_output w r : outcome Id :=
    match r with
    | Returned y => length_result (inspect_length limit fault w y)
    | Raised e => Raised e
    end.

  Lemma pending_length {m} (r : api_result (length_value m) Id) :
    pending_error (length_result r) = pending r.
  Proof. by destruct r. Qed.

  Lemma measure_trace w r :
    fixed_frame model (start_caller r measure_output) (w,pending_error r) (measure_cost r)
      (measured_output w r) (w,pending_error (measured_output w r)).
  Proof.
    destruct r as [y|e]; last apply fixed_final.
    rewrite /measured_output pending_length. eapply fixed_step.
    - eapply LengthStep with (x := y) (r := inspect_length limit fault w y) (after := w);
        [done|by apply size_exact].
    - intros ? ? Hstep. inversion Hstep; subst.
      lazymatch goal with
      | Hcall : size_action _ ?x _ _ _ |- _ =>
          assert (Hxy : x = y) by (simpl in *; congruence);
          rewrite Hxy in Hcall; by apply size_exact in Hcall as [-> ->]
      end.
    - apply fixed_final.
  Qed.

  Variable outside : gmultiset Id.
  Definition measured_roots (out : outcome Id) :=
    match out with
    | Returned _ => outside ⊎ {[+ fault +]}
    | Raised e => projection_roots outside fault e
    end.

  Context `{!objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id), !invGS Σ,
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable γ : object_names.
  Variable η : gname.

  Definition measured_post ε w r (out : outcome Id) : iProp Σ :=
    (⌜out = measured_output w r⌝ ∗ machine_token ε (w,pending_error out) ∗
      sequence_store γ η (storage w) (measured_roots out) ∗
      root γ fault ∗ indicator_root γ id (pending_error out))%I.

  (* If length raises, root the pending exception before releasing
     the local. The reserved exception and the local may have
     the same identity. A pre-existing error passes through. *)
  Lemma wp_measure_output w r ε :
    projection_ownership γ η outside fault (storage w) (output_identity r) -∗
    machine_token ε (w,pending_error r) -∗
    program_wp model ε (start_caller r measure_output) (measured_post ε w r).
  Proof.
    destruct r as [y|e]; iIntros "(Hs & Hfault & Hout) Ht".
    - iApply (wp_length model ε [y] 0 y); first done.
      iExists w. iFrame "Ht". iSplit.
      { iPureIntro. exists (inspect_length limit fault w y), w. by apply size_exact. }
      iIntros (out after Hstep) "Ht". apply size_exact in Hstep as [-> ->].
      rewrite /measured_post /measured_output.
      destruct (inspect_length limit fault w y) as [n|e] eqn:Hlength.
      + iMod (release_sequence_root with "Hs Hout") as "Hs".
        have Hbalance : projection_roots outside fault y ∖ {[+ y +]} = outside ⊎ {[+ fault +]}.
        { rewrite /projection_roots. multiset_solver. }
        iEval (rewrite Hbalance) in "Hs". do 2 iModIntro. by iFrame.
      + have -> := inspection_failure _ _ _ _ _ Hlength.
        iDestruct (sequence_root_live with "Hs Hfault") as %Hlive.
        iMod (root_from_sequence _ _ _ _ fault Hlive with "Hs") as "[Hs He]".
        iMod (release_sequence_root with "Hs Hout") as "Hs".
        iEval (rewrite pending_balance) in "Hs". do 2 iModIntro. by iFrame.
    - iApply program_finished. rewrite /measured_post. by iFrame.
  Qed.
End Measure.
