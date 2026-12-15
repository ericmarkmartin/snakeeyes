From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length
  ReturnObject ReturnUpdate FrameTyping Framing FramedReturn ListPop RelativeIndex RelativePop.
From SnakeEyes.Palladium Require Import PopThen Refinement.

(* For a self-edge the caller recovers the receiver's updated permission.
   A different list instead contributes a separate linear permission. *)
Section Permissions.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable x y : Id.
  Variable target : sequence_header Id.
  Variable contents : list Id.

  Definition other_payload : iProp Σ :=
    if decide (x = y) then emp%I else published γ η y 1 target ListPayload contents.

  Definition both_payloads header rows k w : iProp Σ :=
    (sequence_type γ η header ListPayload rows k w x ∗ other_payload)%I.
End Permissions.

Section Measure.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id),
    !ghost_varG Σ (machine_state (result_world (sequence_state Id) Id) Id)}.
  Variable limit : Z.
  Variable fault : Id.
  Variable fallible : bool.
  Variable γ : object_names.
  Variable η δ ε : gname.
  Local Notation active := (relative_model limit fault fallible).
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation caller := (typed active γ ε objects aux).
  Local Notation linked := (linked_typed active γ δ ε objects aux).
  Local Notation env := (environment Σ (sequence_state Id) Id).
  Local Notation answer w y := (length_result (inspect_length limit fault w y)).

  (* The standard length primitive can propagate all evidence, including
     the permission to the original list, through both length outcomes. *)
  Lemma current_measurement (Γ : env) i y :
    names Γ !! i = Some y ->
    caller Γ (ReturnLength i)
      (λ w out, (⌜out = answer w y⌝ ∗ evidence Γ w)%I).
  Proof.
    intros Hi. eapply TyLength with (x := y); first done.
    apply typed_by_update. iIntros (w) "Hy Hw Henv".
    iSplit.
    { iPureIntro. exists (inspect_length limit fault w y), w. by apply size_exact. }
    iIntros (out after Hstep). apply (size_exact limit fault y w) in Hstep as [-> ->].
    iFrame "Hy". rewrite /length_post. iFrame "Henv". iSplitL "Hw"; last done.
    destruct (inspect_length limit fault w y) as [len|e] eqn:Hresult; first done.
    have -> := inspection_failure limit fault w y e Hresult. by iApply raise_fault.
  Qed.

  Variable x y : Id.
  Variable header target : sequence_header Id.
  Variable items contents : list Id.
  Variable n : Z.
  Variable k : option length_slot.
  Local Notation i := (pop_index (length items) n).
  Local Notation changed := (without_item items i).
  Local Notation saved := (other_payload γ η x y target contents).
  Local Notation state rows := (both_payloads γ η x y target contents header rows k).

  Definition pop_measure_post w (out : outcome Id) : iProp Σ :=
    ((⌜out = answer w y⌝ ∗ state changed w) ∨
      (⌜fallible = true ∧ out = Raised fault⌝ ∗ state items w))%I.

  (* The second frame runs only after a successful deletion. A fault
     during measurement therefore still has the shorter source list. *)
  Theorem measured_pop_typed :
    at_index items i = Some y ->
    linked (with_resource saved (initial γ η x header ListPayload items k))
      (relative_pop n) (ReturnLength 0) pop_measure_post.
  Proof.
    intros Hhit. apply pop_then.
    - intros z Hz. rewrite Hhit in Hz. injection Hz as <-.
      exists [(y,λ w _, state changed w)]. split; first done. split.
      + eapply typed_post; first by eapply current_measurement.
        intros w out. rewrite /evidence big_sepL_singleton /=.
        iIntros "H". by iLeft.
      + intros w. rewrite /evidence big_sepL_singleton /=. by iIntros "$ $".
    - intros [Hmiss|Hfail]; first congruence.
      iIntros (w) "H Hr". iRight. iSplit; first done. by iFrame.
  Qed.
End Measure.
