From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Calls MethodOverload.
From SnakeEyes.Iris Require Import Contract Argument Effects Methods OperatorPhase Comparison
  MethodComparison LengthConversion.

Section Overload.
  Context {Σ : gFunctors} {W Id E : Type}.
  Variable model : overload_model W Id E.
  Variable key : list Z.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Local Notation optional := (api_result (option Id) E).
  Local Notation answer := (api_result bool E).
  Local Notation refs := (success_refs (accepted_ref hold)).
  Local Notation fetch := (read_class_operator model key).
  Local Notation distinguish := (compare_bool (method_comparison model) Unequal).
  Local Notation release := (release_method model).

  Definition class_operator_spec (read : binding Σ Id optional) : iProp Σ :=
    (□ ∀ x w, hold x -∗ runtime w None -∗
      run_effect runtime read x (fetch x) w (λ out _, hold x ∗ refs out))%I.
  Definition overload_spec (entry : binding Σ (Id * Id) answer) : iProp Σ :=
    (□ ∀ x y w, hold x -∗ hold y -∗ runtime w None -∗
      run_effect runtime entry (x,y) (overloaded model key x y) w (λ _ _, hold x ∗ hold y))%I.

  Variable read : binding Σ Id optional.
  Variable compare : binding Σ (Id * Id * comparison) answer.
  Variable drop : binding Σ Id unit.
  Local Notation checked := (generic_rich_bool_spec (method_comparison model) runtime
    (logical_receiver hold) (@eq comparison) compare).
  Local Notation dropped := (drop_value_spec runtime hold release drop).

  Definition left_binding right :=
    optional_binding
      (cleanup_binding (reindex_binding compare (λ left, (left,right,Unequal))) drop)
      (pure_binding (λ _, true)).

  Definition right_body x := dependent_binding (λ right,
    chain_binding (reindex_binding read (λ _ : Id, x)) (left_binding right)).

  Definition right_binding x := optional_binding
    (cleanup_binding (right_body x) drop) (pure_binding (λ _, false)).

  Definition overload_binding := dependent_binding (λ args : Id * Id,
    chain_binding (reindex_binding read snd) (right_binding args.1)).

  Lemma check_left left right w :
    checked -∗ dropped -∗ accepted_ref hold left -∗ hold right -∗ runtime w None -∗
    run_effect runtime (left_binding right) left (compare_left model right left) w
      (λ _ _, hold right).
  Proof.
    iIntros "#Hcompare #Hdrop Hl Hr Hw". destruct left as [left|]; last first.
    { iExists w. by iFrame. }
    iPoseProof ("Hcompare" $! left right Unequal left right Unequal w
      with "[//] [Hl] [Hr] Hw") as "Hcall"; [by iFrame|by iFrame|].
    iApply (run_cleanup runtime (reindex_binding compare (λ l, (l,right,Unequal))) drop left
      (distinguish left right) release w
      (λ _ _, logical_receiver hold left left ∗ logical_receiver hold right right)%I
      with "Hcall").
    iIntros (out mid _) "[[_ Hl] [_ Hr]] Hw".
    iApply (run_wand with "(Hdrop Hl Hw)"). iIntros (u) "H".
    iDestruct "H" as (after Hrelease) "Hw". iExists after. by iFrame.
  Qed.

  Lemma check_right_body x right w :
    class_operator_spec read -∗ checked -∗ dropped -∗
    hold x -∗ hold right -∗ runtime w None -∗
    run_effect runtime (right_body x) right (chain (fetch x) (compare_left model right)) w
      (λ _ _, hold x ∗ hold right)%I.
  Proof.
    iIntros "#Hread #Hcompare #Hdrop Hx Hr Hw".
    iApply (run_chain runtime (reindex_binding read (λ _ : Id, x)) (left_binding right)
      right (fetch x) (compare_left model right) w
      (λ out _, hold right ∗ hold x ∗ refs out)%I with "[Hr Hx Hw] []").
    - iApply (run_effect_frame runtime read x (fetch x) w (λ out _, hold x ∗ refs out)%I
        with "Hr (Hread Hx Hw)").
    - iIntros (e mid _) "(Hr & Hx & _)". by iFrame.
    - iIntros (left mid _) "(Hr & Hx & Hl) Hw".
      iPoseProof (check_left left right mid with "Hcompare Hdrop Hl Hr Hw") as "H".
      iApply (run_effect_frame with "Hx H").
  Qed.

  Lemma check_right x right w :
    class_operator_spec read -∗ checked -∗ dropped -∗
    hold x -∗ accepted_ref hold right -∗ runtime w None -∗
    run_effect runtime (right_binding x) right (found_right model key x right) w
      (λ _ _, hold x).
  Proof.
    iIntros "#Hread #Hcompare #Hdrop Hx Hr Hw". destruct right as [right|]; last first.
    { iExists w. by iFrame. }
    iPoseProof (check_right_body x right w with "Hread Hcompare Hdrop Hx Hr Hw") as "H".
    iApply (run_cleanup runtime (right_body x) drop right
      (chain (fetch x) (compare_left model right)) release w
      (λ _ _, hold x ∗ hold right)%I with "H").
    iIntros (out mid _) "[Hx Hr] Hw".
    iApply (run_wand with "(Hdrop Hr Hw)"). iIntros (u) "H".
    iDestruct "H" as (after Hrelease) "Hw". iExists after. by iFrame.
  Qed.

  (* A missing right attribute skips the left lookup. A failing left
     lookup drops the right temporary. If both attributes are present,
     the two drops follow comparison in left-to-right order. *)
  Lemma implement_overload :
    class_operator_spec read -∗ checked -∗ dropped -∗ overload_spec overload_binding.
  Proof.
    iIntros "#Hread #Hcompare #Hdrop !>" (x y w) "Hx Hy Hw".
    iApply (run_chain runtime (reindex_binding read snd) (right_binding x)
      (x,y) (fetch y) (found_right model key x) w
      (λ out _, hold x ∗ hold y ∗ refs out)%I with "[Hx Hy Hw] []").
    - iApply (run_effect_frame runtime read y (fetch y) w (λ out _, hold y ∗ refs out)%I
        with "Hx (Hread Hy Hw)").
    - iIntros (e mid _) "(Hx & Hy & _)". by iFrame.
    - iIntros (right mid _) "(Hx & Hy & Hr) Hw".
      iPoseProof (check_right x right mid with "Hread Hcompare Hdrop Hx Hr Hw") as "H".
      iApply (run_effect_wand with "H"). iIntros (out after _) "Hx". by iFrame.
  Qed.
End Overload.
