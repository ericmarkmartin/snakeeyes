From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Indexed BuildValue BuildSequence BuildPlan BuildUnits.
From SnakeEyes.Iris Require Import Contract Effects Bind Methods ObjectCall Publication Adoption
  BuildJob BuildDrain BuildGroup BuildMap BuildPlan BuildLink.
From SnakeEyes.CAPI Require Import Unary Reference Binding BuildPlan BuildLink.
Require SnakeEyes.CAPI.VaList SnakeEyes.CAPI.BuildConverter SnakeEyes.CAPI.BuildScalar
  SnakeEyes.CAPI.BuildStrings.
Local Open Scope list_scope.

(* A physical token has enough information to choose the operation.
   The argument proof supplies the effect and any linear resources. *)
Section Dispatch.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Local Notation result := (api_result O E).
  Local Notation hold := (held pointer_value owned).
  Local Notation claim := (adopt runtime pointer_value owned).
  Local Notation task := (program Σ result).
  Variable newref : loc.
  Variable report_null : task.
  Variable make : binding Σ token val.

  Definition take (v : val) : task := invoke claim v finish.
  Definition call k d : task := invoke (BuildConverter.callback k) d take.
  Definition step (t : token) : task :=
    match t.2 with
    | [VaList.Ptr VaList.Object p] =>
        if decide (p = NULL_loc) then report_null
        else if decide (t.1 = plain BuildConverter.NCode)
             then take (val_of_loc p) else call newref p
    | [VaList.Ptr VaList.Builder k; VaList.Ptr VaList.VoidPtr d] => call k d
    | _ => invoke make t take
    end.

  Definition null_spec :=
    (□ ready runtime hold (Job (reject (null_error (objects m))) report_null emp))%I.

  Definition make_spec :=
    ((□ ∀ f n w, runtime w None -∗
      Contract.run make (Runtime.BuildScalar.spelling f, [BuildScalar.actual f n])
        (λ v, object_post runtime owned
          (Runtime.BuildScalar.scalar (integers m) (byte_codec m) (f,n) w) v)) ∗
     (□ ∀ p a w, BuildStrings.storage p a -∗ runtime w None -∗
      Contract.run make (Runtime.BuildStrings.spelling a, BuildStrings.args p a)
        (λ v, BuildStrings.storage p a ∗ object_post runtime owned
          (Runtime.BuildStrings.convert (byte_codec m) (wide m) (none_value (objects m)) a w) v)))%I.

  Lemma collect (b : effect W O E) (back : iProp Σ) v w :
    back -∗ object_post runtime owned (b w) v -∗
    run_effect runtime (take v) tt b w (λ out _, back ∗ success_refs hold out).
  Proof.
    iIntros "Hb H". iEval (rewrite object_post_equiv) in "H".
    iDestruct "H" as (out after Hrun) "H".
    iEval (rewrite -result_reference_equiv) in "H".
    iDestruct "H" as "[Hr Hw]".
    iPoseProof (import_result runtime pointer_value owned v out after with "Hr Hw") as "H".
    iApply (run_wand claim with "H").
    iIntros (seen) "(-> & Href & Hw)". iExists after. by iFrame.
  Qed.

  Lemma retain p x :
    newref_spec runtime receiver owned newref -∗ live_argument receiver p (Some x) -∗
    ready runtime hold (Job (succeed x) (call newref p) (live_argument receiver p (Some x))).
  Proof.
    iIntros "#Hnew Hp" (w) "Hw".
    iApply (wp_wand with "(Hnew Hp Hw)"). iIntros (v) "(_ & Hp & Hr & Hw)".
    iApply (collect with "Hp"). iExists (Returned x),w. by iFrame.
  Qed.

  Lemma transfer p x :
    live_argument owned p (Some x) -∗
    ready runtime hold (Job (succeed x) (take (val_of_loc p)) emp).
  Proof.
    iIntros "[%Hp Hx]" (w) "Hw". iApply (collect with "[]"); first done.
    iExists (Returned x),w. iSplit; first done. iFrame "Hw". iExists p.
    iFrame. by rewrite val_to_of_loc.
  Qed.

  Lemma callback k d b back :
    converter runtime owned k d b back -∗ ready runtime hold (Job b (call k d) back).
  Proof.
    iIntros "H" (w) "Hw". iApply (wp_wand with "(H Hw)").
    iIntros (v) "[Hb Hr]". by iApply (collect with "Hb Hr").
  Qed.

  Lemma numeric f n :
    make_spec -∗ ready runtime hold
      (Job (Runtime.BuildScalar.scalar (integers m) (byte_codec m) (f,n))
        (step (Runtime.BuildScalar.spelling f, [BuildScalar.actual f n])) emp).
  Proof.
    have -> : step (Runtime.BuildScalar.spelling f, [BuildScalar.actual f n]) =
      invoke make (Runtime.BuildScalar.spelling f, [BuildScalar.actual f n]) take
      by destruct f.
    iIntros "[#H _]" (w) "Hw". iApply (run_wand with "(H Hw)").
    iIntros (v) "Hr". by iApply (collect with "[] Hr").
  Qed.

  Lemma string p a :
    make_spec -∗ BuildStrings.storage p a -∗ ready runtime hold
      (Job (Runtime.BuildStrings.convert (byte_codec m) (wide m) (none_value (objects m)) a)
        (step (Runtime.BuildStrings.spelling a, BuildStrings.args p a)) (BuildStrings.storage p a)).
  Proof.
    have -> : step (Runtime.BuildStrings.spelling a, BuildStrings.args p a) =
      invoke make (Runtime.BuildStrings.spelling a, BuildStrings.args p a) take
      by destruct a as [k n s]; destruct k,n.
    iIntros "[_ #H] Hp" (w) "Hw". iApply (run_wand with "(H Hp Hw)").
    iIntros (v) "[Hp Hr]". by iApply (collect with "Hp Hr").
  Qed.

  Theorem dispatch_spec :
    newref_spec runtime receiver owned newref -∗ null_spec -∗ make_spec -∗
    convert_spec runtime hold erase step (BuildLink.action m)
      (before_unit runtime receiver owned) (after_unit receiver).
  Proof.
    iIntros "#Hnew #Hnull #Hmake !>" ([t p [x|]|f n|p a|t k d b back]) "H".
    - iDestruct "H" as "[%Hp Hx]".
      have Hnz : p ≠ NULL_loc by intros ->.
      rewrite /leaf /erase /physical /step /= decide_False //.
      destruct t.
      + iApply (retain with "Hnew"). by iFrame.
      + iApply (retain with "Hnew"). by iFrame.
      + iApply transfer. by iFrame.
    - iDestruct "H" as %->. rewrite /leaf /erase /physical /step /= decide_True //.
      iIntros (w) "Hw".
      iApply (run_effect_wand runtime report_null tt (reject (null_error (objects m))) w
        ((λ out _, emp ∗ success_refs hold out)%I)
        ((λ out _, after_unit receiver (Object (W:=W) (E:=E) t NULL_loc None) ∗ success_refs hold out)%I)
        with "(Hnull Hw)").
      iIntros (out final _) "[_ $]". by destruct t.
    - by iApply (numeric with "Hmake").
    - by iApply (string with "Hmake H").
    - by iApply (callback with "H").
  Qed.

  (* Constructor and storage services remain implementation obligations.
     Reference transfer and converter execution use existing C contracts. *)
  Variable raised : E -> iProp Σ.
  Variable private : array_kind -> BuildSequence.cursor O -> nat -> iProp Σ.
  Variable svc : services Σ O E.
  Variable seq : array_kind -> entries Σ O E (BuildSequence.cursor O).
  Variable dict : dict_entries Σ O E.
  Variable singleton : task.

  Theorem assemble :
    □ services_spec (objects m) (replace_error m) (arrays m) (dictionaries m)
      runtime hold raised private svc seq dict -∗
    □ ready runtime hold (none (objects m) singleton) -∗
    newref_spec runtime receiver owned newref -∗ null_spec -∗ make_spec -∗
    obligations m runtime receiver owned hold raised private svc seq dict singleton
      (hand_out pointer_value owned) step.
  Proof.
    iIntros "Hservices Hnone Hnew Hnull Hmake". iFrame. iSplit.
    - iApply (export_result runtime pointer_value owned (val_of_loc NULL_loc)).
      by rewrite /pointer_value val_to_of_loc.
    - by iApply (dispatch_spec with "Hnew Hnull Hmake").
  Qed.
End Dispatch.
