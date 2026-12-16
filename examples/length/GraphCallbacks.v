From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Length Truth Condition GuardedAppend ContainerSize Indexed
  SequenceStorage GraphCollection GraphCollectionAPI GraphList GraphListEdit GraphSlot GraphSigned
  SignedScript GraphSize GraphTruth AppendLength AppendTruth ResolvedTruth.
From SnakeEyes.Iris Require Import Contract Effects AppendLength.
From SnakeEyes.CAPI Require Import Unary Binary Size Truth Reference.
Require SnakeEyes.CAPI.Construction SnakeEyes.Iris.Condition.
From SnakeEyes.Palladium Require Import Language TruthTest Select.
From SnakeEyes.CPython Require Import TruthCode TruthOps TruthDispatch Truth SizeDispatch Size
  Payload Container BuiltinLength ListCells ListLength.
From SnakeEyes.Examples.Length Require Import Code Proof AppendLength ResolvedTruth GraphDispatch GraphSlots Condition ConditionTrace.
Require SnakeEyes.Examples.Truth.GraphTruth.

Local Notation maximum := (max_int ssize_t).
Section Clients.
  Context `{Countable Id, !refinedcG Σ}.
  Variable cfg : collection_config Id.
  Variable profile : edit_profile cfg.
  Variable f : entries.
  Local Notation state := (queue_state Id).
  Variable enabled : state -> Id -> bool.
  Variable runtime : state -> option Id -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Local Notation sq := (AppendLength.callbacks cfg profile maximum report_seven).
  Local Notation mp := (AppendLength.mapping cfg maximum).
  Local Notation valid := SignedScript.available.
  Local Notation marked := (λ _ : Id, @None bool).
  Local Notation test := (AppendTruth.has_bool enabled).
  Local Notation predicate := (AppendTruth.predicate cfg profile).
  Local Notation slots := (GraphTruth.slots cfg maximum sq valid marked test).
  Local Notation methods := (GraphTruth.measure cfg maximum sq valid mp).
  Local Notation status := (GraphTruth.predicate predicate).
  Local Notation ask := (ask_truth slots status methods).
  Local Notation lookup := (GraphSize.lookup cfg maximum sq valid ObjectSize).
  Local Notation missing := (unavailable cfg ObjectSize).
  Local Notation invoke := (GraphSize.invoke cfg maximum sq mp).
  Local Notation ready := (installation cfg profile f runtime receiver enabled).
  Local Notation loan := (Construction.loan receiver).
  Local Notation granted w x xs := (admit_size profile w x (S (length xs))).
  Local Notation changed w x h xs :=
    (if granted w x xs then edit w x h (xs ++ [x]) else w).
  Local Notation result w x xs v :=
    (if granted w x xs then Returned v else Raised (memory cfg)).
  Local Notation called := (link_truth cfg sq valid mp marked test predicate (append_truth f)
    (GraphSlots.method f) runtime receiver).

  (* The sequence and mapping bodies already come from the truth
     installation. Only the size dispatcher and diagnostics remain. *)
  Definition remaining env size : iProp Σ :=
    (method_tables (suites cfg sq valid) (GraphSlots.method f) runtime receiver ∗
     fntbl_entry (py_type env) SizeCode.impl_Py_TYPE ∗
     (□ ∀ d, format_literal runtime (message env d) d) ∗
     type_error_spec (diagnostic_failure cfg) runtime receiver (SizeDispatch.type_error env) ∗
     exports ObjectSize false env size size)%I.

  Lemma complete env size :
    remaining env size -∗
    length_entries cfg sq valid mp (GraphSlots.method f) runtime receiver -∗
    size_resources cfg sq valid mp (GraphSlots.method f) runtime receiver env size.
  Proof.
    iIntros "(Htables & Htype & Hmsg & Hfail & Hexports) Hslots". iFrame.
  Qed.

  Context {F : Type}.
  Variable callback : F -> runtime_action state Id unit.
  Variable payload : Z -> runtime_action state Id Id.
  Variable exception : state -> Id -> Prop.
  Local Notation model := (RuntimeModel maximum lookup missing invoke callback payload exception).

  (* Mapping length runs first. A nonempty inherited mapping takes
     the true edge, so object size invokes the appending method. *)
  Lemma wp_inherited helpers append tenv senv client truth size p x w h xs :
    subclass cfg w x h xs -> enabled w x = false ->
    0 < Z.of_nat (length xs) <= maximum ->
    fntbl_entry client (impl_client_guarded_length truth size) -∗
    ready helpers append tenv truth -∗ remaining senv size -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v,
      ⌜guard_trace model ask x w 2%nat (result w x xs 7) (changed w x h xs)⌝ ∗
      ⌜val_to_Z v ssize_t = Some (if granted w x xs then 7 else -1)⌝ ∗
      receiver p x ∗ runtime (changed w x h xs) (pending (result w x xs 7)) }}.
  Proof.
    iIntros (Hsub Hno Hfit) "Hfn Hready Hsize Hp Hw".
    iDestruct (GraphSlots.install with "Hready") as "[Htruth Hslots]".
    iPoseProof (complete with "Hsize Hslots") as "Hsize".
    iPoseProof (wp_guarded_graph cfg sq valid mp marked test predicate (append_truth f)
      (GraphSlots.method f) runtime receiver callback payload exception
      tenv senv client truth size p x w with "Hfn Htruth Hsize Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (k out after [Hcall Htrace]) "(%Hv & Hp & Hw)".
    have Hguard := inherited_nonempty cfg profile maximum report_seven enabled
      w x h xs Hsub Hno Hfit.
    have Htest := by_storage cfg profile maximum report_seven enabled
      w x h xs Hsub Hno (proj2 Hfit).
    have Hpositive : negb (Nat.eqb (length xs) 0) = true
      by destruct (length xs); [lia|done].
    rewrite Hpositive in Htest.
    destruct (proj1 (guard_known model ask x w _ _ k out after Htest) Htrace) as [_ ->].
    destruct (proj1 (Hguard _ _) Hcall) as [-> ->].
    destruct (granted w x xs); by iFrame.
  Qed.

  (* With nb_bool installed, successful append means false. The
     uncalled size service and its diagnostics need no assumptions. *)
  Lemma wp_status helpers append tenv client truth size p x w h xs :
    subclass cfg w x h xs -> enabled w x = true ->
    fntbl_entry client (impl_client_guarded_length truth size) -∗
    ready helpers append tenv truth -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v,
      ⌜guard_trace model ask x w (guard_steps (result w x xs false))
        (result w x xs 0) (changed w x h xs)⌝ ∗
      ⌜val_to_Z v ssize_t = Some (if granted w x xs then 0 else -1)⌝ ∗
      receiver p x ∗ runtime (changed w x h xs) (pending (result w x xs false)) }}.
  Proof.
    iIntros (Hsub Hyes) "Hfn Hready Hp Hw".
    iDestruct (GraphSlots.install with "Hready") as "[Htruth Hslots]".
    iPoseProof (called tenv truth with "Htruth Hslots") as "Htest".
    have Hrun := by_append cfg profile maximum report_seven enabled w x h xs Hsub Hyes.
    have Hskip : result w x xs false <> Returned true by destruct (granted w x xs).
    iPoseProof (wp_early slots status methods runtime receiver client truth size p x w
      _ _ Hrun Hskip with "Hfn Htest Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(%Hv & Hp & Hw)".
    iFrame "Hp Hw". iSplit; last by destruct (granted w x xs).
    iPureIntro. apply (guard_known model ask x w _ _ _ _ _ Hrun). split; last done.
    apply guarded_exact.
    exists (result w x xs false), (changed w x h xs). split; last by destruct (granted w x xs).
    by apply Hrun.
  Qed.

  Local Notation value how p q w x xs :=
    (if granted w x xs then pick how p q false else NULL_loc).

  Lemma wp_choose helpers append tenv how client truth copy frame p q x y w h xs :
    subclass cfg w x h xs -> enabled w x = true ->
    Iris.Condition.lends loan frame p x -> Iris.Condition.lends loan frame q y ->
    fntbl_entry client (operand_body how truth copy) -∗ ready helpers append tenv truth -∗
    promotion runtime receiver owned copy -∗ frame -∗ runtime w None -∗
    WP call_pair client p q {{ v,
      ⌜operand_trace model ask tt how x y w (select_steps (result w x xs false))
        (result w x xs (pick how x y false)) (changed w x h xs)⌝ ∗
      ⌜val_to_loc v = Some (value how p q w x xs)⌝ ∗ frame ∗
      new_ref_result runtime owned (result w x xs (pick how x y false))
        (changed w x h xs) v }}.
  Proof.
    iIntros (Hsub Hyes Hl Hr) "Hfn Hready Hcopy Hframe Hw".
    iDestruct (GraphSlots.install with "Hready") as "[Htruth Hslots]".
    iPoseProof (wp_operand_graph cfg sq valid mp marked test predicate (append_truth f)
      (GraphSlots.method f) runtime receiver owned callback payload exception
      tenv how client truth copy frame p q x y w Hl Hr
      with "Hfn Htruth Hslots Hcopy Hframe Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (r after [Hcall Htrace]) "(%Hv & $ & Hresult)".
    have Htest := by_append cfg profile maximum report_seven enabled w x h xs Hsub Hyes.
    destruct (proj1 (Htest _ _) Hcall) as [-> ->].
    by destruct (granted w x xs); iFrame.
  Qed.
End Clients.
