From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Length LengthConversion.
From SnakeEyes.Iris Require Import Contract Effects Methods.

Section Conversion.
  Context {Σ : gFunctors} {W Id E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable maximum : Z.
  Variable index : Id -> effect W (Id * Z) E.
  Variable release : Id -> option E -> W -> W -> Prop.
  Variable fault : length_fault -> W -> E -> W -> Prop.
  Local Notation result := (api_result (length_value maximum) E).
  Local Notation indexed := (api_result (Id * Z) E).

  Definition hold_index (r : Id * Z) := hold r.1.

  Definition acquire_index_spec (entry : binding Σ Id indexed) : iProp Σ :=
    (□ ∀ value w, hold value -∗ runtime w None -∗
      run_effect runtime entry value (index value) w
        (λ out _, hold value ∗ success_refs hold_index out))%I.

  Definition drop_value_spec (entry : binding Σ Id unit) : iProp Σ :=
    (□ ∀ obj err w, hold obj -∗ runtime w err -∗
      run entry obj (λ _, ∃ after, ⌜release obj err w after⌝ ∗ runtime after err))%I.

  Definition length_fault_spec (entry : binding Σ length_fault result) : iProp Σ :=
    (□ ∀ why w, runtime w None -∗
      run_effect runtime entry why (reject (fault why)) w (λ _ _, emp))%I.

  (* The index operation borrows the original value. Its owned result,
     if any, survives release of the original value. *)
  Lemma run_extract_length acquire drop value w :
    acquire_index_spec acquire -∗ drop_value_spec drop -∗
    hold value -∗ runtime w None -∗
    run_effect runtime (cleanup_binding acquire drop) value (extract_length index release value) w
      (λ out _, success_refs hold_index out).
  Proof.
    iIntros "#Hindex #Hdrop Hv Hw".
    iApply (run_cleanup with "(Hindex Hv Hw)").
    iIntros (out mid _) "[Hv Hout] Hw". iApply (run_wand with "(Hdrop Hv Hw)").
    iIntros (u) "H". iDestruct "H" as (after Hrelease) "Hw". iExists after. by iFrame.
  Qed.

  (* A negative result drops its temporary before constructing the
     exception. The overflow path constructs the exception first. *)
  Definition finish_binding (drop : binding Σ Id unit) (fail : binding Σ length_fault result)
      : binding Σ (Id * Z) result.
  Proof.
    refine {| run := λ pair Φ, match classify_length maximum pair.2 with
    | Returned n => run drop pair.1 (λ _, Φ (Returned n))
    | Raised NegativeLength => run drop pair.1 (λ _, run fail NegativeLength Φ)
    | Raised LengthOverflow => run fail LengthOverflow (λ out, run drop pair.1 (λ _, Φ out))
    end |}.
    iIntros (pair Φ Ψ) "H Hk". destruct (classify_length maximum pair.2) as [n|[]].
    - iApply (run_wand with "H"). iIntros (u) "H". by iApply "Hk".
    - iApply (run_wand with "H"). iIntros (u) "H". by iApply (run_wand with "H Hk").
    - iApply (run_wand with "H"). iIntros (out) "H". iApply (run_wand with "H").
      iIntros (u) "H". by iApply "Hk".
  Defined.

  Lemma run_finish_length drop fail r w :
    drop_value_spec drop -∗ length_fault_spec fail -∗
    hold_index r -∗ runtime w None -∗
    run_effect runtime (finish_binding drop fail) r (finish_length maximum release fault r) w
      (λ _ _, emp)%I.
  Proof.
    iIntros "#Hdrop #Hfail Hr Hw".
    rewrite /run_effect /finish_binding /finish_length /=.
    destruct (classify_length maximum r.2) as [n|[]].
    - iApply (run_wand with "(Hdrop Hr Hw)"). iIntros (u) "H".
      iDestruct "H" as (after Hrelease) "Hw". iExists after. iFrame.
      iPureIntro. by exists w.
    - iApply (run_wand with "(Hdrop Hr Hw)"). iIntros (u) "H".
      iDestruct "H" as (ready Hrelease) "Hw".
      iApply (run_wand with "(Hfail Hw)"). iIntros (out) "H".
      iDestruct "H" as (after Hfault) "[_ Hw]". iExists after. iFrame.
      iPureIntro. by exists ready.
    - iApply (run_wand with "(Hfail Hw)"). iIntros (out) "H".
      iDestruct "H" as (ready Hfault) "[_ Hw]".
      iApply (run_wand with "(Hdrop Hr Hw)"). iIntros (u) "H".
      iDestruct "H" as (after Hrelease) "Hw". iExists after. iFrame.
      iPureIntro. by exists ready.
  Qed.

  Definition conversion_binding (acquire : binding Σ Id indexed) drop fail :=
    chain_binding (cleanup_binding acquire drop) (finish_binding drop fail).

  Lemma implement_length_conversion acquire drop fail :
    acquire_index_spec acquire -∗ drop_value_spec drop -∗ length_fault_spec fail -∗
    length_conversion_spec runtime hold maximum (convert_length maximum index release fault)
      (conversion_binding acquire drop fail).
  Proof.
    iIntros "#Hindex #Hdrop #Hfault !>" (value w) "Hv Hw".
    iPoseProof (run_extract_length with "Hindex Hdrop Hv Hw") as "H".
    iApply (run_chain with "H []").
    - by iIntros (e after _) "_".
    - iIntros (r mid _) "Hr Hw". iApply (run_finish_length with "Hdrop Hfault Hr Hw").
  Qed.
End Conversion.
