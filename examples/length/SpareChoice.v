From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Mutation SequenceStorage Result
  Effects EffectTrace Length Truth Condition GuardedAppend GraphCollection GraphList GraphListEdit
  GraphSlot GraphSigned SignedScript GraphSize GraphTruth AppendLength AppendTruth.
From SnakeEyes.Palladium Require Import Language TruthTest Select.
From SnakeEyes.Iris Require Import Contract Ownership SequenceStorage Publication Condition.
From SnakeEyes.CAPI Require Import Unary Binary Truth.
From SnakeEyes.CPython Require Import ReferenceCounts ReservePool ListRuntime ListSizeLoan
  SizeDispatch TruthCode TruthOps TruthDispatch ListCells ListAppend ListSlots ListSelfAppend ListRetain.
From SnakeEyes.Examples.Length Require Import Code Proof PairedDispatch TruthFields
  TruthCallback TruthMapping AppendLength Condition ConditionTrace SpareDispatch SpareGraph SelectionDispatch.
Local Open Scope Z_scope.

Section Retain.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).

  (* Py_NewRef increments the count in this very graph. The original
     root remains with the caller, even if the low word saturates. *)
  Lemma wp_copy copy x w err :
    promote_code copy -∗ root γ x -∗ runtime w err -∗
    WP call_ptr copy (ptr x) {{ v, ⌜v = val_of_loc (ptr x)⌝ ∗
      root γ x ∗ root γ x ∗ runtime w err }}.
  Proof.
    iIntros "Hcode Hx Hw".
    iAssert ⌜live (sequence_heap w) x⌝%I as %Hlive.
    { iDestruct "Hw" as (roots pool _) "[Hseq _]".
      by iApply (sequence_root_live with "Hseq Hx"). }
    iDestruct (list_retain_live token γ η ptr outside resident reserve x w err Hlive with "Hw")
      as (k Hk) "[Hlo Hclose]".
    iPoseProof (wp_counted_choice copy (ptr x) k Hk with "Hcode Hlo") as "H".
    iApply wp_fupd. iApply (wp_wand with "H"). iIntros (v) "[-> Hlo]".
    iMod ("Hclose" with "Hlo") as "[[_ Hnew] Hw]". by iFrame.
  Qed.
End Retain.

Section Execution.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Context {F : Type}.
  Variable cfg : collection_config Id.
  Variable profile : edit_profile cfg.
  Local Notation state := (queue_state Id).
  Variable enabled : state -> Id -> bool.
  Variable callback : F -> runtime_action state Id unit.
  Variable payload : Z -> runtime_action state Id Id.
  Variable exception : state -> Id -> Prop.
  Variable effects : sequence_effects Id loc.
  Variable w : state.
  Variable x : Id.
  Variable h : sequence_header Id.
  Variable xs : list Id.
  Variable env : truth_symbols.
  Variable tables : table_kind -> loc.
  Local Notation p := (ptr x).
  Local Notation t := (ptr (sequence_class h)).
  Local Notation n := (Z.of_nat (length xs)).
  Local Notation fields := (metadata env t tables).
  Local Notation grown := (edit w x h (xs ++ [x])).
  Local Notation active w := (runtime (graph w) None).
  Local Notation did_append :=
    (append_call (storage_arrays effects) x xs (graph w) x (Returned tt) (graph grown)).
  Local Notation ask := (question cfg profile enabled).
  Local Notation dispatch := (model cfg profile callback payload exception).
  Hypothesis sub : subclass cfg w x h xs.
  Hypothesis ordinary : ordinary_pointer env p.
  Hypothesis admitted : admit_size profile w x (S (length xs)) = true.
  Hypothesis spare : forall base cap,
    list_slots token base (ptr <$> xs) cap -∗ ⌜n < cap⌝.

  Local Notation loan := (logical_handle (root γ)).
  Local Notation chosen how y := (pick how x y false).
  Local Notation traced how y :=
    (operand_trace dispatch ask tt how x y w 3%nat (Returned (chosen how y)) grown).

  Lemma matching how y : enabled w x = true -> traced how y.
  Proof.
    intros Hyes. have Htest := answered cfg profile enabled w x h xs sub admitted Hyes.
    exact (operand_known dispatch ask tt how x y w (Returned false) grown
      (proj2 (Htest _ _) (conj eq_refl eq_refl))).
  Qed.

  Theorem wp_choose how frame y client truth copy append appenv nb mp sq :
    enabled w x = true -> lends loan frame x x -> lends loan frame y y ->
    fntbl_entry client (operand_body how truth copy) -∗
    direct_entries env nb truth append -∗ append_entries appenv append -∗ promote_code copy -∗
    fields (test_targets nb mp sq) -∗ frame -∗ active w -∗
    WP call_pair client p (ptr y) {{ v,
      ⌜v = val_of_loc (ptr (chosen how y)) ∧ did_append ∧ traced how y⌝ ∗
      fields (test_targets nb mp sq) ∗ frame ∗ root γ (chosen how y) ∗ active grown }}.
  Proof.
    iIntros (Hyes Hl Hr) "Hfn Htruth Happend Hcopy Hfields Hframe Hw".
    iApply (select_body (E:=Id) with "Hfn").
    iPoseProof (run_status token γ η ptr outside resident reserve effects
      (graph w) x h xs env tables (proj1 sub) ordinary spare (E:=Id)
      truth append appenv nb mp sq with "Htruth Happend Hfields Hw") as "H".
    iApply (run_wand (truth_binding (Exception:=Id) IsTrue truth) with "H").
    iIntros (r) "(-> & %Hdone & Hfields & Hw)".
    iDestruct (Iris.Condition.selected loan how frame x x y y false Hl Hr
      with "Hframe") as "[[_ Hz] Hback]".
    iPoseProof (wp_copy token γ η ptr outside resident reserve copy (chosen how y)
      (graph grown) None with "Hcopy Hz Hw") as "H".
    have Hptr : pick how p (ptr y) false = ptr (chosen how y) by destruct how.
    rewrite Hptr. iApply (wp_wand with "H"). iIntros (v) "(-> & Hz & Hnew & Hw)".
    iDestruct ("Hback" with "[Hz]") as "Hframe"; first by iFrame.
    iFrame. iPureIntro. split; first done. split; first done. by apply matching.
  Qed.

  (* One caller root for two pointer occurrences. The result adds
     a second root, independently of the self-edge in the new list. *)
  Corollary wp_alias how client truth copy append appenv nb mp sq :
    enabled w x = true ->
    fntbl_entry client (operand_body how truth copy) -∗
    direct_entries env nb truth append -∗ append_entries appenv append -∗ promote_code copy -∗
    fields (test_targets nb mp sq) -∗ root γ x -∗ active w -∗
    WP call_pair client p p {{ v,
      ⌜v = val_of_loc p ∧ did_append ∧
        operand_trace dispatch ask tt how x x w 3%nat (Returned x) grown⌝ ∗
      fields (test_targets nb mp sq) ∗ root γ x ∗ root γ x ∗ active grown }}.
  Proof.
    iIntros (Hyes) "Hfn Htruth Happend Hcopy Hfields Hx Hw".
    iPoseProof (wp_choose how (loan x x) x client truth copy append appenv nb mp sq Hyes
      (same loan x x) (same loan x x) with "Hfn Htruth Happend Hcopy Hfields [Hx] Hw") as "H";
      first by iFrame.
    iApply (wp_wand with "H"). iIntros (v) "(%Htrace & Hfields & [_ Hx] & Hnew & Hw)".
    by destruct how; iFrame.
  Qed.
End Execution.
