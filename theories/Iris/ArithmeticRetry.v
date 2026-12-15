From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Methods OperatorSlots MethodComparison MethodArithmetic.
From SnakeEyes.Iris Require Import Contract Argument Effects Methods MethodInvocation
  ComparisonResult LengthConversion.

Section Retry.
  Context {Σ : gFunctors} `{Countable Id} {W E : Type}.
  Variable protocol : numeric_protocol W Id E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Local Notation args := (Id * Id)%type.
  Local Notation result := (api_result Id E).
  Local Notation raw := (binding Σ args result).
  Local Notation test := (binding Σ (Id * Id * Id) bool).
  Local Notation marker := (declined_object (numeric_results protocol)).
  Local Notation release := (release_comparison (numeric_results protocol)).
  Local Notation same := (same_operand_type (slot_types protocol)).
  Implicit Types (action next : Id -> Id -> effect W Id E) (guard : Id -> Id -> W -> Id -> bool).

  Definition raw_spec action (entry : raw) : iProp Σ :=
    (□ ∀ x y w, hold x -∗ hold y -∗ runtime w None -∗
      run_effect runtime entry (x,y) (action x y) w
        (λ out _, hold x ∗ hold y ∗ success_refs hold out))%I.

  Definition pair_method (entry : binding Σ (Id * list Id) result) : raw :=
    reindex_binding entry (λ a, (a.1,[a.2])).

  Lemma invoke_pair (call : Id -> list Id -> effect W Id E) entry :
    invocation_spec runtime hold call entry -∗
    raw_spec (λ x y, call x [y]) (pair_method entry).
  Proof.
    iIntros "#H !>" (x y w) "Hx Hy Hw".
    iPoseProof ("H" $! x [y] w with "Hx [Hy] Hw") as "Hcall"; first by iFrame.
    iApply (run_effect_wand with "Hcall").
    iIntros (out after _) "(Hx & [Hy _] & Hv)". by iFrame.
  Qed.

  Definition flip_method (entry : raw) : raw :=
    reindex_binding entry (λ a, (a.2,a.1)).

  Lemma invoke_flip action entry :
    raw_spec action entry -∗ raw_spec (λ x y, action y x) (flip_method entry).
  Proof.
    iIntros "#H !>" (x y w) "Hx Hy Hw".
    iApply (run_effect_wand runtime entry (y,x) (action y x) w
      (λ out _, hold y ∗ hold x ∗ success_refs hold out)%I with "(H Hy Hx Hw)").
    iIntros (out after _) "(Hy & Hx & Hv)". by iFrame.
  Qed.

  Definition raw_decline source : raw := reindex_binding (supplied_marker source) fst.

  Lemma invoke_decline source :
    marker_spec (numeric_results protocol) runtime hold source -∗
    raw_spec (λ _ _, succeed marker) (raw_decline source).
  Proof.
    iIntros "#H !>" (x y w) "Hx Hy Hw".
    iApply (run_wand source with "(H Hw)"). iIntros (v) "(-> & Hv & Hw)".
    iExists w. by iFrame.
  Qed.

  Definition retry_condition_spec guard (check : test) : iProp Σ :=
    (□ ∀ x y v w, hold x -∗ hold y -∗ hold v -∗ runtime w None -∗ run check (x,y,v) (λ b,
      ⌜b = guard x y w v⌝ ∗ hold x ∗ hold y ∗ hold v ∗ runtime w None))%I.

  Definition same_type_spec (check : binding Σ args bool) : iProp Σ :=
    (□ ∀ x y w, hold x -∗ hold y -∗ runtime w None -∗ run check (x,y) (λ b,
      ⌜b = same w x y⌝ ∗ hold x ∗ hold y ∗ runtime w None))%I.

  Definition from_reverse (check : binding Σ Id bool) : test := reindex_binding check snd.

  Lemma check_reverse check :
    marker_test_spec (numeric_results protocol) runtime hold check -∗
    retry_condition_spec (λ _ _, retry_right protocol) (from_reverse check).
  Proof.
    iIntros "#H !>" (x y v w) "Hx Hy Hv Hw".
    iApply (run_wand check with "(H Hv Hw)"). iIntros (b) "(-> & Hv & Hw)". by iFrame.
  Qed.

  (* Inspect the operands' current classes only after a decline. *)
  Definition from_forward (check : binding Σ Id bool) (types : binding Σ args bool) : test.
  Proof.
    refine {| run := λ a Φ, run check a.2 (λ b,
      if b then run types a.1 (λ equal, Φ (negb equal)) else Φ false) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros ([|]) "H".
    - iApply (run_wand with "H"). iIntros (b) "H". by iApply "Hk".
    - by iApply "Hk".
  Defined.

  Lemma check_forward check types :
    marker_test_spec (numeric_results protocol) runtime hold check -∗
    same_type_spec types -∗
    retry_condition_spec (retry_left protocol) (from_forward check types).
  Proof.
    iIntros "#H #Ht !>" (x y v w) "Hx Hy Hv Hw".
    iApply (run_wand check with "(H Hv Hw)"). iIntros (b) "(-> & Hv & Hw)".
    rewrite /retry_left. case_bool_decide; last by iFrame.
    iApply (run_wand types with "(Ht Hx Hy Hw)"). iIntros (b) "(-> & Hx & Hy & Hw)".
    by iFrame.
  Qed.

  Definition retry_value (check : test) (drop : binding Σ Id unit) (second : raw)
      (a : args) : binding Σ Id result.
  Proof.
    refine {| run := λ v Φ, run check (a,v) (λ b,
      if b then run drop v (λ _, run second a Φ) else Φ (Returned v)) |}.
    iIntros (v Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros ([|]) "H".
    - iApply (run_wand with "H"). iIntros (u) "H". by iApply (run_wand with "H Hk").
    - by iApply "Hk".
  Defined.

  Definition retry_binding (first : raw) check drop second :=
    dependent_binding (λ a, chain_binding first (retry_value check drop second a)).

  (* The successful branch transfers exactly one result to its caller.
     A retry spends the temporary before invoking the next method. *)
  Lemma implement_retry action guard next first check drop second :
    raw_spec action first -∗ retry_condition_spec guard check -∗
    drop_value_spec runtime hold release drop -∗ raw_spec next second -∗
    raw_spec (λ x y, retry_call protocol (action x y) (guard x y) (next x y))
      (retry_binding first check drop second).
  Proof.
    iIntros "#Hfirst #Hcheck #Hdrop #Hsecond !>" (x y w) "Hx Hy Hw".
    rewrite /retry_call.
    iApply (run_chain runtime first (retry_value check drop second (x,y)) (x,y)
      (action x y) _ w (λ out _, hold x ∗ hold y ∗ success_refs hold out)%I
      with "(Hfirst Hx Hy Hw) []").
    - by iIntros (e mid _) "H".
    - iIntros (v mid _) "(Hx & Hy & Hv) Hw".
      iApply (run_wand check with "(Hcheck Hx Hy Hv Hw)").
      iIntros (b) "(-> & Hx & Hy & Hv & Hw)". destruct (guard x y mid v).
      + iApply (run_wand drop with "(Hdrop Hv Hw)"). iIntros (u) "H".
        iDestruct "H" as (start Hrelease) "Hw".
        iApply (run_wand second with "(Hsecond Hx Hy Hw)"). iIntros (out) "H".
        iDestruct "H" as (after Hstep) "[Hrefs Hw]". iExists after. iFrame.
        iPureIntro. by exists start.
      + iExists mid. by iFrame.
  Qed.
End Retry.
