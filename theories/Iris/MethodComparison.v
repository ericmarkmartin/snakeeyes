From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Calls Methods MethodComparison.
From SnakeEyes.Iris Require Import Contract Effects Methods OperatorPhase ComparisonDispatch
  ComparisonResult.

(* Here the binding passes logical identities as handles. A concrete
   implementation can refine this convention using its handle relation. *)
Definition logical_receiver {Σ : gFunctors} {Id : Type}
    (hold : Id -> iProp Σ) (arg obj : Id) := (⌜arg = obj⌝ ∗ hold obj)%I.

Section Selection.
  Context {Σ : gFunctors} `{Countable Id} {W E Slot : Type}.
  Variable methods : method_model W Id Slot E.
  Variable protocol : comparison_protocol W Id E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable captured : method_target Id -> iProp Σ.
  Local Notation arg := (Id * Id * comparison)%type.
  Local Notation result := (api_result (option Id) E).
  Local Notation target := (api_result (method_target Id) E).
  Local Notation returns := (api_result Id E).
  Local Notation refs := (success_refs (accepted_ref hold)).
  Local Notation comparisons := (method_comparisons methods protocol).

  Lemma checked_truth_from_unary test :
    unary_spec runtime (logical_receiver hold) (result_truth protocol) test -∗
    checked_truth_spec protocol runtime hold test.
  Proof.
    iIntros "#Htest !>" (v w) "Hv Hw".
    iApply (run_unary _ _ _ _ v v w with "Htest [Hv] Hw"); first by iFrame.
    iIntros (out after Hstep) "[_ Hv] Hw". iExists after. by iFrame.
  Qed.

  Definition compare_body_binding (call : Id -> binding Σ (method_target Id) returns)
      drop (inspect : binding Σ Id result) other :=
    chain_binding (cleanup_binding (call other) drop) inspect.

  Lemma run_compare_body y t w call drop inspect :
    target_call_spec methods runtime hold captured [y] (call y) -∗
    target_drop_spec methods runtime captured drop -∗
    inspect_spec protocol runtime hold inspect -∗
    captured t -∗ hold y -∗ runtime w None -∗
    run_effect runtime (compare_body_binding call drop inspect y) t
      (compare_target methods protocol y t) w (λ out _, hold y ∗ refs out)%I.
  Proof.
    iIntros "Hcall Hdrop #Hinspect Ht Hy Hw".
    iPoseProof (call_and_release methods runtime hold captured [y] (call y) drop t w
      with "Hcall Hdrop Ht [Hy] Hw") as "H"; first by iFrame.
    iApply (run_chain with "H []").
    - iIntros (e after _) "[[Hy _] _]". by iFrame.
    - iIntros (obj mid _) "[[Hy _] Hobj] Hw".
      iApply (run_effect_frame with "Hy (Hinspect Hobj Hw)").
  Qed.

  Definition clear_comparison_spec (clear : binding Σ unit unit) : iProp Σ :=
    (□ ∀ e w, runtime w (Some e) -∗ run clear tt (λ _,
       ∃ after, ⌜clear_lookup_error protocol e w after⌝ ∗ runtime after None))%I.

  Definition descriptor_binding (prepare : binding Σ Id target)
      (body : binding Σ (method_target Id) result) (clear : binding Σ unit unit)
      (decline : binding Σ unit result) : binding Σ Id result.
  Proof.
    refine {| run := λ x Φ, run prepare x (λ ready, match ready with
    | Returned t => run body t Φ
    | Raised _ => run clear tt (λ _, run decline tt Φ)
    end) |}.
    iIntros (x Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros ([t|e]) "H".
    - by iApply (run_wand with "H Hk").
    - iApply (run_wand with "H"). iIntros (u) "H". by iApply (run_wand with "H Hk").
  Defined.

  Lemma run_compare_descriptor op d x y w prepare call drop inspect clear decline :
    lookup_comparison methods protocol op w x = ComparisonDescriptor d ->
    prepare_spec methods runtime (logical_receiver hold) captured (comparison_name op) d prepare -∗
    target_call_spec methods runtime hold captured [y] (call y) -∗
    target_drop_spec methods runtime captured drop -∗
    inspect_spec protocol runtime hold inspect -∗ clear_comparison_spec clear -∗
    decline_spec protocol runtime hold decline -∗ hold x -∗ hold y -∗ runtime w None -∗
    run_effect runtime (descriptor_binding prepare (compare_body_binding call drop inspect y)
      clear decline) x (compare_descriptor methods protocol d x y) w
      (λ out _, hold x ∗ hold y ∗ refs out)%I.
  Proof.
    iIntros (Hlookup) "#Hprep Hcall Hdrop Hinspect #Hclear #Hdecline Hx Hy Hw".
    apply found_comparison in Hlookup as [_ Hfound].
    iApply (run_wand prepare with "(Hprep [//] [Hx] Hw)"); first by iFrame.
    iIntros (out) "H". iDestruct "H" as (first Hprepare) "(([_ Hx] & Ht) & Hw)".
    destruct out as [t|e].
    - iPoseProof (run_compare_body with "Hcall Hdrop Hinspect Ht Hy Hw") as "H".
      iApply (run_wand with "H"). iIntros (out) "H".
      iDestruct "H" as (after Hbody) "[Hout Hw]". iExists after. iFrame.
      iPureIntro. by exists (Returned t), first.
    - iApply (run_wand clear with "(Hclear Hw)"). iIntros (u) "H".
      iDestruct "H" as (ready Hclear) "Hw".
      iApply (run_wand decline with "(Hdecline Hw)"). iIntros (out) "H".
      iDestruct "H" as (after Hdecline) "[Hout Hw]". iExists after. iFrame.
      iPureIntro. exists (Raised e), first. split; first done. by exists ready.
  Qed.

  Definition comparison_lookup_spec (read : binding Σ (Id * comparison) (comparison_route Id))
      : iProp Σ :=
    (□ ∀ x op w, hold x -∗ runtime w None -∗ run read (x,op) (λ route,
      ⌜route = lookup_comparison methods protocol op w x⌝ ∗ hold x ∗ runtime w None))%I.

  Definition method_slot_binding (read : binding Σ (Id * comparison) (comparison_route Id))
      (prepare : comparison -> Id -> binding Σ Id target)
      (call : Id -> binding Σ (method_target Id) returns) (drop : binding Σ (method_target Id) unit)
      (inspect : binding Σ Id result) (clear : binding Σ unit unit)
      (decline : binding Σ unit result) : binding Σ arg result.
  Proof.
    refine {| run := λ a Φ, run read (a.1.1, a.2) (λ route, match route with
      | NoComparisonSlot => Φ (Returned None)
      | NoComparisonMethod => run decline tt Φ
      | ComparisonDescriptor d => run (descriptor_binding (prepare a.2 d)
          (compare_body_binding call drop inspect a.1.2) clear decline) a.1.1 Φ
      end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros ([| |d]) "H".
    - by iApply "Hk".
    - by iApply (run_wand with "H Hk").
    - by iApply (run_wand with "H Hk").
  Defined.

  Definition method_slot_spec (entry : binding Σ arg result) : iProp Σ :=
    (□ ∀ x y op w, hold x -∗ hold y -∗ runtime w None -∗
      run_effect runtime entry (x,y,op) (method_attempt methods protocol op x y) w
       (λ out _, hold x ∗ hold y ∗ refs out))%I.

  Lemma implement_method_slot read prepare call drop inspect clear decline :
    comparison_lookup_spec read -∗
    (□ ∀ op d, prepare_spec methods runtime (logical_receiver hold) captured
      (comparison_name op) d (prepare op d)) -∗
    (□ ∀ y, target_call_spec methods runtime hold captured [y] (call y)) -∗
    target_drop_spec methods runtime captured drop -∗
    inspect_spec protocol runtime hold inspect -∗ clear_comparison_spec clear -∗
    decline_spec protocol runtime hold decline -∗
    method_slot_spec (method_slot_binding read prepare call drop inspect clear decline).
  Proof.
    iIntros "#Hlookup #Hprepare #Hcall #Hdrop #Hinspect #Hclear #Hdecline !>" (x y op w)
      "Hx Hy Hw".
    iApply (run_wand read with "(Hlookup Hx Hw)"). iIntros (route) "(%Hroute & Hx & Hw)".
    rewrite /method_attempt -Hroute. destruct route as [| |d].
    - iExists w. by iFrame.
    - iApply (run_wand decline with "(Hdecline Hw)"). iIntros (out) "H".
      iDestruct "H" as (after Hdecline) "[Hout Hw]". iExists after. by iFrame.
    - iApply (run_compare_descriptor op d x y w (prepare op d) call drop inspect clear decline
        (eq_sym Hroute) with "(Hprepare) (Hcall) Hdrop Hinspect Hclear Hdecline Hx Hy Hw").
  Qed.

  Definition reflected_binding (entry : binding Σ arg result) (reverse : bool)
      : binding Σ arg result.
  Proof.
    refine {| run := λ a, run entry
      (if reverse then (a.1.2, a.1.1, swapped a.2) else a) |}.
    intros a. apply run_wand.
  Defined.

  (* The reversed operation is invoked on the right operand. Both
     loans return in their original order to the enclosing dispatcher. *)
  Lemma implement_reflection entry :
    method_slot_spec entry -∗
    comparison_slot_spec comparisons runtime (logical_receiver hold) hold
      (@eq comparison) (reflected_binding entry).
  Proof.
    iIntros "#Hslot !>" (p q tag x y op reverse w Heq) "[%Hp Hx] [%Hq Hy] Hw".
    subst p q tag. destruct reverse.
    - iApply (run_effect_wand with "(Hslot Hy Hx Hw)").
      iIntros (out after _) "(Hy & Hx & Hresult)". by iFrame.
    - iApply (run_effect_wand with "(Hslot Hx Hy Hw)").
      iIntros (out after _) "(Hx & Hy & Hresult)". by iFrame.
  Qed.
End Selection.
