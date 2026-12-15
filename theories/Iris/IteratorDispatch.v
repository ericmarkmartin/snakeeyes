From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Protocol Iteration IteratorObjects IteratorDispatch.
From SnakeEyes.Iris Require Import Contract Effects Methods LengthConversion Iteration
  ObjectCall Publication RootedOperation.

Section Dispatch.
  Context {Σ : gFunctors} {W O S E : Type}.
  Variable protocol : iteration_protocol W O S E.
  Variable kind : iteration_kind.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation result := (api_result O E).
  Local Notation op := (binding Σ O result).
  Local Notation refs := (success_refs hold).
  Local Notation choice := (iterator_choice protocol kind).
  Local Notation valid := (iterator_valid protocol kind).
  Local Notation check := (validate_iterator protocol kind).
  Local Notation release := (release_iterator protocol).
  Local Notation invalid x := (reject (iteration_failure protocol (InvalidIterator kind x))).
  Local Notation missing x := (reject (iteration_failure protocol (MissingIterator kind x))).
  Local Notation invoke := (call_iterator protocol kind).
  Local Notation objects := (iterator_objects protocol).
  Local Notation construct x := (create_iterator objects (ByIndex x)).
  Local Notation route := (iterator_route protocol kind).
  Local Notation get := (get_iterator protocol kind).

  Local Notation rooted_operation := (rooted_operation runtime hold).

  Definition validation_test (test : binding Σ O bool) : iProp Σ :=
    (□ ∀ value w, hold value -∗ runtime w None -∗
      run test value (λ b, ⌜b = valid w value⌝ ∗ hold value ∗ runtime w None))%I.

  Definition validation_spec (validate : op) : iProp Σ :=
    (□ ∀ value w, hold value -∗ runtime w None -∗
      run_effect runtime validate value (check value) w (λ out _, refs out))%I.

  Definition validation_binding (test : binding Σ O bool) (fail : op)
      (drop : binding Σ O unit) : op.
  Proof.
    refine {| run := λ value Φ, run test value (λ b, if b then Φ (Returned value)
      else run (cleanup_binding fail drop) value Φ) |}.
    iIntros (value Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros ([|]) "H".
    - by iApply "Hk".
    - by iApply (run_wand with "H Hk").
  Defined.

  (* A successful check transfers the result unchanged. On rejection,
     format the failure while the returned object is live, then spend
     that temporary in the world left by the formatter. *)
  Lemma implement_validation test fail drop :
    validation_test test -∗ rooted_operation (λ x, invalid x) fail -∗
    drop_value_spec runtime hold release drop -∗
    validation_spec (validation_binding test fail drop).
  Proof.
    iIntros "#Htest #Hfail #Hdrop !>" (v w) "Hv Hw".
    iApply (run_wand test with "(Htest Hv Hw)"). iIntros (b) "(-> & Hv & Hw)".
    rewrite /validate_iterator. destruct (valid w v).
    - iExists w. by iFrame.
    - iApply (run_cleanup runtime fail drop v (invalid v) release w
        (λ out _, hold v ∗ refs out)%I with "(Hfail Hv Hw)").
      iIntros (out mid _) "[Hv Hout] Hw".
      iApply (run_wand with "(Hdrop Hv Hw)"). iIntros (u) "H".
      iDestruct "H" as (after Hrelease) "Hw". iExists after. by iFrame.
  Qed.

  Definition iterator_read_spec (read : binding Σ O (iter_route S)) : iProp Σ :=
    (□ ∀ x w, hold x -∗ runtime w None -∗ run read x (λ tag,
      ⌜tag = choice x w⌝ ∗ hold x ∗ runtime w None))%I.

  Definition iterator_slot_spec (slots : S -> op) : iProp Σ :=
    (□ ∀ s x w, ⌜choice x w = IterMethod s⌝ -∗ hold x -∗ runtime w None -∗
      run_effect runtime (slots s) x (invoke s x) w (λ out _, hold x ∗ refs out))%I.

  Definition iterator_branch (slots : S -> op) (validate fallback fail : op) tag :=
    match tag with
    | IterMethod s => chain_binding (slots s) validate
    | SequenceFallback => match kind with Synchronous => fallback | Asynchronous => fail end
    | NotIterable => fail
    end.

  Definition iterator_binding (read : binding Σ O (iter_route S)) (slots : S -> op) (validate fallback fail : op) : op.
  Proof.
    refine {| run := λ x Φ, run read x (λ tag, run (iterator_branch slots validate fallback fail tag) x Φ) |}.
    iIntros (x Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros (tag) "H". by iApply (run_wand with "H Hk").
  Defined.

  Lemma implement_get_iterator read slots validate fallback fail :
    iterator_read_spec read -∗ iterator_slot_spec slots -∗ validation_spec validate -∗
    rooted_operation (λ x, construct x) fallback -∗ rooted_operation (λ x, missing x) fail -∗
    rooted_operation get (iterator_binding read slots validate fallback fail).
  Proof.
    iIntros "#Hread #Hslots #Hvalidate #Hmake #Hfail !>" (x w) "Hx Hw".
    iApply (run_wand read with "(Hread Hx Hw)"). iIntros (tag) "(-> & Hx & Hw)".
    iAssert (run_effect runtime (iterator_branch slots validate fallback fail (choice x w))
      x (route (choice x w) x) w (λ out _, hold x ∗ refs out)%I) with "[Hx Hw]" as "H".
    { rewrite /iterator_branch /iterator_route. destruct (choice x w) as [s| |] eqn:Htag.
      - iApply (run_chain runtime (slots s) validate x (invoke s x) check w
          (λ out _, hold x ∗ refs out)%I with "(Hslots [//] Hx Hw) []").
        + by iIntros (e mid _) "H".
        + iIntros (v mid _) "[Hx Hv] Hw". iApply (run_effect_frame with "Hx (Hvalidate Hv Hw)").
      - destruct kind; [by iApply ("Hmake" with "Hx Hw")|by iApply ("Hfail" with "Hx Hw")].
      - by iApply ("Hfail" with "Hx Hw"). }
    iApply (run_wand with "H"). iIntros (out) "H". iDestruct "H" as (after Hstep) "[Hrefs Hw]".
    iExists after. iFrame. iPureIntro. by apply get_iterator_exact.
  Qed.

  Lemma publish_iterator {V} denotes (owns : O -> O -> iProp Σ)
      (publish : binding Σ result V) entry :
    publication_spec runtime hold denotes owns publish -∗ rooted_operation get entry -∗
    generic_get_iter_spec runtime (logical_handle hold) (features objects)
      (iteration_slot protocol) (iterator_route protocol) kind
      (owned_binding denotes owns (publish_binding entry publish)).
  Proof. apply publish_rooted. Qed.
End Dispatch.
