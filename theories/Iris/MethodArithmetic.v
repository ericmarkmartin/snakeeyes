From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Methods MethodComparison MethodOverload MethodArithmetic.
From SnakeEyes.Iris Require Import Contract Argument Effects Methods OperatorPhase MethodInvocation
  ComparisonResult LengthConversion MethodOverload ArithmeticRetry.

Section Arithmetic.
  Context {Σ : gFunctors} `{Countable Id} {W Slot E : Type}.
  Variable methods : method_model W Id Slot E.
  Variable protocol : numeric_protocol W Id E.
  Variable method : numeric_method.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Local Notation args := (Id * Id)%type.
  Local Notation result := (api_result Id E).
  Local Notation raw := (binding Σ args result).
  Local Notation choice := (api_result (option Id) E).
  Local Notation attempt := (binding Σ args choice).
  Local Notation forward := (numeric_name method ForwardMethod).
  Local Notation reverse := (numeric_name method ReverseMethod).
  Local Notation inplace := (numeric_name method InPlaceMethod).
  Local Notation outcomes := (numeric_results protocol).
  Local Notation marker := (declined_object outcomes).
  Local Notation release := (release_comparison outcomes).
  Local Notation maybe key := (maybe_numeric methods protocol key).
  Local Notation called := (raw_spec runtime hold).
  Local Notation after_check := (after_override methods protocol method).
  Local Notation dispatch := (dispatch_order methods protocol method).
  Local Notation route := (numeric_order protocol method).

  Definition order_spec (read : binding Σ args method_order) : iProp Σ :=
    (□ ∀ x y w, hold x -∗ hold y -∗ runtime w None -∗
      run read (x,y) (λ order, ⌜order = route x y w⌝ ∗ hold x ∗ hold y ∗ runtime w None))%I.

  Definition choose_method (changed same : raw) (a : args) : binding Σ bool result.
  Proof.
    refine {| run := λ b : bool, run (if b then changed else same) a |}.
    intros b. apply run_wand.
  Defined.

  Definition override_binding (check : binding Σ args (api_result bool E)) changed same :=
    dependent_binding (λ a, chain_binding check (choose_method changed same a)).

  Lemma implement_override check changed same :
    overload_spec (overloads protocol) reverse runtime hold check -∗
    called (reverse_first methods protocol method) changed -∗
    called (forward_call methods protocol method true) same -∗
    called (dispatch CheckOverride) (override_binding check changed same).
  Proof.
    iIntros "#Hcheck #Hchanged #Hsame !>" (x y w) "Hx Hy Hw".
    iApply (run_chain runtime check (choose_method changed same (x,y)) (x,y)
      (overloaded (overloads protocol) reverse x y) (after_check x y) w
      (λ _ _, hold x ∗ hold y)%I with "(Hcheck Hx Hy Hw) []").
    - iIntros (e mid _) "[Hx Hy]". by iFrame.
    - iIntros ([|] mid _) "[Hx Hy] Hw".
      + by iApply ("Hchanged" with "Hx Hy Hw").
      + by iApply ("Hsame" with "Hx Hy Hw").
  Qed.

  Definition route_binding (read : binding Σ args method_order) (steps : method_order -> raw) : raw.
  Proof.
    refine {| run := λ a Φ, run read a (λ order, run (steps order) a Φ) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros (order) "H". by iApply (run_wand with "H Hk").
  Defined.

  Lemma implement_routing read steps :
    order_spec read -∗ (□ ∀ order, called (dispatch order) (steps order)) -∗
    called (shared_call methods protocol method) (route_binding read steps).
  Proof.
    iIntros "#Hread #Hsteps !>" (x y w) "Hx Hy Hw".
    iApply (run_wand read with "(Hread Hx Hy Hw)"). iIntros (order) "(-> & Hx & Hy & Hw)".
    by iApply ("Hsteps" $! (route x y w) with "Hx Hy Hw").
  Qed.

  Variable read : binding Σ args method_order.
  Variable check : binding Σ args (api_result bool E).
  Variable left right : raw.
  Variable test : binding Σ Id bool.
  Variable types : binding Σ args bool.
  Variable drop : binding Σ Id unit.
  Variable source : binding Σ unit Id.
  Local Notation declined := (raw_decline (E := E) source).
  Local Notation reflected := (flip_method right).
  Local Notation left_test := (from_forward test types).
  Local Notation right_test := (from_reverse test).

  Definition forward_binding (again : bool) :=
    retry_binding left left_test drop (if again then reflected else declined).

  Definition reverse_binding :=
    retry_binding reflected right_test drop (forward_binding false).

  Definition method_steps order : raw :=
    match order with
    | NoMethod => declined
    | OnlyReverse => reflected
    | OnlyForward => forward_binding false
    | ForwardThenReverse => forward_binding true
    | CheckOverride => override_binding check reverse_binding (forward_binding true)
    end.

  Definition shared_binding := route_binding read method_steps.

  Lemma implement_shared_call :
    order_spec read -∗ overload_spec (overloads protocol) reverse runtime hold check -∗
    called (maybe forward) left -∗ called (maybe reverse) right -∗
    marker_test_spec outcomes runtime hold test -∗ same_type_spec protocol runtime hold types -∗
    drop_value_spec runtime hold release drop -∗ marker_spec outcomes runtime hold source -∗
    called (shared_call methods protocol method) shared_binding.
  Proof.
    iIntros "#Horder #Hcheck #Hleft #Hright #Htest #Htypes #Hdrop #Hsource".
    iPoseProof (invoke_decline protocol runtime hold source with "Hsource") as "#Hdecline".
    iPoseProof (invoke_flip runtime hold (maybe reverse) right with "Hright") as "#Hreverse".
    iPoseProof (check_forward protocol runtime hold test types with "Htest Htypes") as "#Hforward".
    iPoseProof (check_reverse protocol runtime hold test with "Htest") as "#Hback".
    iAssert (□ ∀ again, called (forward_call methods protocol method again)
      (forward_binding again))%I as "#Hrun".
    { iIntros "!>" ([|]).
      - iApply (implement_retry protocol runtime hold (maybe forward) (retry_left protocol)
          (λ x y, maybe reverse y x) left left_test drop reflected
          with "Hleft Hforward Hdrop Hreverse").
      - iApply (implement_retry protocol runtime hold (maybe forward) (retry_left protocol)
          (λ _ _, succeed marker) left left_test drop declined
          with "Hleft Hforward Hdrop Hdecline"). }
    iApply (implement_routing read method_steps with "Horder []").
    iIntros "!>" (order). destruct order.
    - iExact "Hdecline".
    - iExact "Hreverse".
    - by iApply ("Hrun" $! false).
    - by iApply ("Hrun" $! true).
    - iApply (implement_override check reverse_binding (forward_binding true)
        with "Hcheck [] (Hrun)").
      iApply (implement_retry protocol runtime hold (λ x y, maybe reverse y x)
        (λ _ _, retry_right protocol) (forward_call methods protocol method false)
        reflected right_test drop (forward_binding false) with "Hreverse Hback Hdrop (Hrun)").
  Qed.

  Definition attempt_spec (action : Id -> Id -> effect W (option Id) E) (entry : attempt) : iProp Σ :=
    (□ ∀ x y w, hold x -∗ hold y -∗ runtime w None -∗
      run_effect runtime entry (x,y) (action x y) w
        (λ out _, hold x ∗ hold y ∗ success_refs (accepted_ref hold) out))%I.

  Lemma finish_attempt (action : Id -> Id -> effect W Id E) entry inspect :
    called action entry -∗ inspect_spec outcomes runtime hold inspect -∗
    attempt_spec (λ x y, chain (action x y) (inspect_result outcomes))
      (chain_binding entry inspect).
  Proof.
    iIntros "#Hentry #Hinspect !>" (x y w) "Hx Hy Hw".
    iApply (run_chain runtime entry inspect (x,y) (action x y) (inspect_result outcomes) w
      (λ out _, hold x ∗ hold y ∗ success_refs hold out)%I with "(Hentry Hx Hy Hw) []").
    - iIntros (e mid _) "(Hx & Hy & _)". by iFrame.
    - iIntros (v mid _) "(Hx & Hy & Hv) Hw".
      iApply (run_effect_wand with "(Hinspect Hv Hw)"). iIntros (out after _) "Hrefs". by iFrame.
  Qed.

  Lemma implement_arithmetic inspect :
    called (shared_call methods protocol method) shared_binding -∗
    inspect_spec outcomes runtime hold inspect -∗
    attempt_spec (arithmetic_attempt methods protocol method) (chain_binding shared_binding inspect).
  Proof. apply finish_attempt. Qed.

  Lemma implement_inplace entry inspect :
    invocation_spec runtime hold (required_numeric methods protocol inplace) entry -∗
    inspect_spec outcomes runtime hold inspect -∗
    attempt_spec (inplace_attempt methods protocol method)
      (chain_binding (pair_method entry) inspect).
  Proof.
    iIntros "#Hcall #Hinspect".
    iApply (finish_attempt (λ x y, required_numeric methods protocol inplace x [y])
      (pair_method entry) inspect with "[] Hinspect").
    by iApply (invoke_pair runtime hold (required_numeric methods protocol inplace) entry).
  Qed.
End Arithmetic.
