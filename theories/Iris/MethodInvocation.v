From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Methods MethodComparison MethodArithmetic.
From SnakeEyes.Iris Require Import Contract Argument Effects Methods MethodComparison ComparisonResult.

Section Invocation.
  Context {Σ : gFunctors} `{Countable Id} {W Slot E : Type}.
  Variable methods : method_model W Id Slot E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable captured : method_target Id -> iProp Σ.
  Variable key : list Z.
  Local Notation args := (Id * list Id)%type.
  Local Notation result := (api_result Id E).
  Local Notation target := (api_result (method_target Id) E).
  Local Notation actuals xs := ([∗ list] a ∈ xs, hold a)%I.
  Local Notation lookup := (find_special (method_attrs methods) key).

  Definition special_read_spec (read : binding Σ Id (option Id)) : iProp Σ :=
    (□ ∀ x w, hold x -∗ runtime w None -∗ run read x (λ selected,
      ⌜selected = lookup w x⌝ ∗ hold x ∗ runtime w None))%I.

  Definition absent_method_spec (absent : Id -> effect W Id E)
      (entry : binding Σ Id result) : iProp Σ :=
    (□ ∀ x w, ⌜lookup w x = None⌝ -∗ hold x -∗ runtime w None -∗
      run_effect runtime entry x (absent x) w (λ out _, hold x ∗ success_refs hold out))%I.

  Definition invocation_spec (action : Id -> list Id -> effect W Id E)
      (entry : binding Σ args result) : iProp Σ :=
    (□ ∀ x xs w, hold x -∗ actuals xs -∗ runtime w None -∗
      run_effect runtime entry (x,xs) (action x xs) w
        (λ out _, hold x ∗ actuals xs ∗ success_refs hold out))%I.

  Definition invocation_binding (read : binding Σ Id (option Id))
      (prepare : Id -> binding Σ Id target)
      (call : list Id -> binding Σ (method_target Id) result)
      (drop : binding Σ (method_target Id) unit) (absent : binding Σ Id result)
      : binding Σ args result.
  Proof.
    refine {| run := λ a Φ, run read a.1 (λ selected, match selected with
    | Some d => run (method_binding (prepare d) (call a.2) drop) a.1 Φ
    | None => run absent a.1 Φ end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros ([d|]) "H"; by iApply (run_wand with "H Hk").
  Defined.

  Lemma implement_invocation read prepare call drop absent missing :
    special_read_spec read -∗
    (□ ∀ d, prepare_spec methods runtime (logical_receiver hold) captured key d (prepare d)) -∗
    (□ ∀ xs, target_call_spec methods runtime hold captured xs (call xs)) -∗
    target_drop_spec methods runtime captured drop -∗ absent_method_spec missing absent -∗
    invocation_spec (invoke_or methods key missing)
      (invocation_binding read prepare call drop absent).
  Proof.
    iIntros "#Hread #Hprepare #Hcall #Hdrop #Hmissing !>" (x xs w) "Hx Hxs Hw".
    iApply (run_wand read with "(Hread Hx Hw)"). iIntros (selected) "(%Hlookup & Hx & Hw)".
    rewrite /run_effect /invoke_or -Hlookup. destruct selected as [d|].
    - iPoseProof (run_selected_method methods runtime (logical_receiver hold) hold captured
        key d xs (prepare d) (call xs) drop x x w (eq_sym Hlookup)
        with "(Hprepare) (Hcall) Hdrop [Hx] Hxs Hw") as "H"; first by iFrame.
      iApply (run_effect_wand with "H"). iIntros (out after _) "[[_ Hx] Hrest]". by iFrame.
    - iApply (run_effect_wand with "(Hmissing [] Hx Hw)"); first by iPureIntro; symmetry.
      iIntros (out after _) "[Hx Hv]". by iFrame.
  Qed.

  Variable protocol : numeric_protocol W Id E.

  Definition supplied_marker (source : binding Σ unit Id) : binding Σ Id result.
  Proof.
    refine {| run := λ _ Φ, run source tt (λ obj, Φ (Returned obj)) |}.
    iIntros (x Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (obj) "H". by iApply "Hk".
  Defined.

  Lemma missing_declines source :
    marker_spec (numeric_results protocol) runtime hold source -∗
    absent_method_spec (λ _, succeed (declined_object (numeric_results protocol)))
      (supplied_marker source).
  Proof.
    iIntros "#Hsource !>" (x w _) "Hx Hw".
    iApply (run_wand source with "(Hsource Hw)"). iIntros (obj) "(-> & Ho & Hw)".
    iExists w. by iFrame.
  Qed.

  Lemma missing_raises entry :
    invocation_spec (invoke_or methods key (λ x, reject (missing_numeric protocol key x))) entry -∗
    invocation_spec (required_numeric methods protocol key) entry.
  Proof.
    iIntros "#H !>" (x xs w) "Hx Hxs Hw".
    iApply (run_wand entry with "(H Hx Hxs Hw)"). iIntros (out) "Hout".
    iDestruct "Hout" as (after Haction) "[Hrefs Hw]". iExists after. iFrame.
    iPureIntro. by apply required_exact.
  Qed.
End Invocation.
