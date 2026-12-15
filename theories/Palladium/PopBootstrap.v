From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length
  ReturnObject ReturnUpdate FrameTyping Framing FramedReturn ListPop RelativeIndex RelativePop.
From SnakeEyes.Iris Require Import RootList.
From SnakeEyes.Palladium Require Import Identity PairOperations PairBootstrap Initialization
  FrameLink FrameSafety PopMeasurement ListEdits MeasuredUpdate PopTrace.
From iris.program_logic Require Import adequacy.

Section Initial.
  Context `{Countable Id}.
  Variable h : object_heap Id.
  Variable methods : gmap Id length_slot.
  Variable x y : Id.
  Variable header target : sequence_header Id.
  Variable items contents : list Id.
  Local Notation row hd xs := (hd,Published ListPayload xs).
  Local Notation valid z hd xs := (object_at h z (sequence_record hd (Published ListPayload xs))).

  (* [contents] describes a different returned list. It is ignored
     when the selected cell is the receiver itself. *)
  Definition nested_start :=
    SequenceState
      (SequenceWorld h (if decide (x = y) then {[x := row header items]}
        else {[x := row header items; y := row target contents]}))
      methods.

  Lemma outer_start :
    published_row header ListPayload items x nested_start.
  Proof.
    rewrite /published_row /nested_start /=.
    case_decide; first by rewrite lookup_singleton_eq. by rewrite lookup_insert_eq.
  Qed.

  Variable fault : Id.
  Context (Σ : gFunctors) `{!objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Local Notation saved γ η := (other_payload γ η x y target contents).
  Local Notation source γ η := (initial γ η x header ListPayload items None).

  (* Start the program with just one local root. In the distinct case
     the pair initializer supplies the second payload permission, then
     its auxiliary root is released before the first instruction. *)
  Theorem bootstrap_nested :
    heap_closed h -> valid x header items -> (x ≠ y -> valid y target contents) ->
    live h fault ->
    ⊢ |==> ∃ γ η,
      list_roots γ [x] ∗ graph_runtime objects γ id (sequence_extra fault γ η) nested_start None ∗
      evidence (with_resource (saved γ η) (source γ η)) nested_start.
  Proof.
    intros Hclosed Hx Hy Hfault. rewrite /nested_start.
    destruct (decide (x = y)) as [Heq|Hne].
    - iMod (bootstrap_sequence fault h x header ListPayload items Σ Hclosed Hx Hfault)
        as (γ η) "(Hroots & Hw & Henv)".
      iEval (rewrite /evidence /initial big_sepL_singleton /= /sequence_type) in "Henv".
      iDestruct "Henv" as "[Hpub _]".
      iModIntro. iExists γ, η. iFrame "Hroots". iSplitL "Hw"; first done.
      rewrite resource_evidence; last done. rewrite /evidence /initial big_sepL_singleton
        /= /sequence_type /other_payload decide_True; last done. by iFrame.
    - iMod (bootstrap_pair h (x,y) (header,target) (ListPayload,ListPayload) (items,contents)
        Σ fault Hne Hclosed Hx (Hy Hne) Hfault) as (γ η) "(Hroots & Hw & Henv)".
      iEval (rewrite /list_roots big_sepL_cons big_sepL_singleton) in "Hroots".
      iDestruct "Hroots" as "[Hx Hy]".
      iEval (rewrite state_store) in "Hw".
      iDestruct "Hw" as (rs) "(Hs & Hfault & _)".
      iMod (release_sequence_root with "Hs Hy") as "Hs".
      iEval (rewrite (pair_evidence _ _ _ _ _ _ _ _ _ First) /row_permission /sequence_type)
        in "Henv".
      iDestruct "Henv" as "([Hpub _] & Hother & _)".
      iModIntro. iExists γ, η. iSplitL "Hx"; first by rewrite /list_roots big_sepL_singleton.
      iSplitL "Hs Hfault".
      { rewrite state_store. iExists (rs ∖ {[+ y +]}). iFrame "Hfault". done. }
      rewrite resource_evidence; last done. rewrite /evidence /initial big_sepL_singleton
        /= /sequence_type /other_payload decide_False; last done.
      by iFrame "Hpub Hother".
  Qed.
End Initial.
