From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Attributes Result Effects Length Truth Methods MethodTruth.
From SnakeEyes.Iris Require Import Ownership Contract Effects Size Truth Attributes Methods.

Section Conversion.
  Context {Σ : gFunctors} {W E Id : Type}.
  Variable protocol : boolean_protocol W Id E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Local Notation result := (api_result bool E).

  Definition boolean_check_spec (entry : binding Σ Id result) : iProp Σ :=
    (□ ∀ value w, hold value -∗ runtime w None -∗
      run_effect runtime entry value (check_boolean protocol value) w (λ _ _, hold value))%I.

  Definition boolean_drop_spec (entry : binding Σ Id unit) : iProp Σ :=
    (□ ∀ value err w, hold value -∗ runtime w err -∗
      run entry value (λ _, ∃ after, ⌜drop_boolean_result protocol value err w after⌝ ∗
        runtime after err))%I.

  Lemma run_boolean_conversion check release value w :
    boolean_check_spec check -∗ boolean_drop_spec release -∗
    hold value -∗ runtime w None -∗
    run_effect runtime (cleanup_binding check release) value (consume_boolean protocol value) w
      (λ _ _, emp)%I.
  Proof.
    iIntros "#Hcheck #Hrelease Hv Hw".
    iApply (run_cleanup with "(Hcheck Hv Hw)").
    iIntros (out mid _) "Hv Hw". iApply (run_wand with "(Hrelease Hv Hw)").
    iIntros (u) "H". iDestruct "H" as (after Hrelease) "Hw".
    iExists after. by iFrame.
  Qed.
End Conversion.

Section Protocol.
  Context {Σ : gFunctors} `{Countable Id}.
  Context {W E Slot Handle : Type}.
  Variable model : method_model W Id Slot E.
  Variable protocol : boolean_protocol W Id E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : Handle -> Id -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable captured : method_target Id -> iProp Σ.
  Local Notation attrs := (method_attrs model).
  Local Notation target_result := (api_result (method_target Id) E).
  Local Notation obj_result := (api_result Id E).
  Local Notation result := (api_result bool E).

  Definition boolean_call (call : binding Σ (method_target Id) obj_result)
      (check : binding Σ Id result) release drop :=
    cleanup_binding (chain_binding call (cleanup_binding check release)) drop.

  (* A failed call still drops the captured target. A successful one
     returns an owned value, which is released before the target. *)
  Lemma run_boolean_call call check release drop t w :
    target_call_spec model runtime hold captured [] call -∗
    boolean_check_spec protocol runtime hold check -∗
    boolean_drop_spec protocol runtime hold release -∗
    target_drop_spec model runtime captured drop -∗
    captured t -∗ runtime w None -∗
    run_effect runtime (boolean_call call check release drop) t (call_boolean model protocol t) w
      (λ _ _, emp)%I.
  Proof.
    iIntros "#Hcall #Hcheck #Hrelease #Hdrop Ht Hw".
    iPoseProof ("Hcall" $! t w with "Ht [] Hw") as "H"; first done.
    iApply (run_cleanup runtime _ drop _ _ _ _ (λ _ _, captured t) with "[H]").
    - iApply (run_chain with "H []").
      + iIntros (e after _) "[$ _]".
      + iIntros (value mid _) "(Ht & _ & Hv) Hw".
        iPoseProof (run_boolean_conversion with "Hcheck Hrelease Hv Hw") as "Hrun".
        iApply (run_effect_wand with "Hrun").
        iIntros (out after _) "_". done.
    - iIntros (out mid _) "Ht Hw". iApply (run_wand with "(Hdrop Ht Hw)").
      iIntros (u) "H". iDestruct "H" as (after Hdrop) "Hw".
      iExists after. by iFrame.
  Qed.

  Definition bool_binding (prepare : binding Σ Handle target_result) call check release drop :=
    chain_binding prepare (boolean_call call check release drop).

  Lemma implement_bool_slot d prepare call check release drop :
    prepare_spec model runtime receiver captured bool_name d prepare -∗
    target_call_spec model runtime hold captured [] call -∗
    boolean_check_spec protocol runtime hold check -∗
    boolean_drop_spec protocol runtime hold release -∗
    target_drop_spec model runtime captured drop -∗
    selected_spec runtime receiver (find_special attrs bool_name) (Some d)
      (method_bool model protocol d) (bool_binding prepare call check release drop).
  Proof.
    iIntros "#Hprepare #Hcall #Hcheck #Hrelease #Hdrop !>" (p x w Hselected) "Hp Hw".
    iPoseProof ("Hprepare" $! p x w with "[//] Hp Hw") as "H".
    iApply (run_chain runtime _ _ _ _ (call_boolean model protocol) _ _
      (λ _ _, receiver p x) with "H []").
    - iIntros (e after _) "[$ _]".
    - iIntros (t mid _) "[Hp Ht] Hw".
      iPoseProof (run_boolean_call with "Hcall Hcheck Hrelease Hdrop Ht Hw") as "Hrun".
      iApply (run_effect_wand with "Hrun").
      iIntros (out after _) "_". done.
  Qed.

  Variable maximum : Z.
  Variable convert_length : Id -> effect W (length_value maximum) E.
  Local Notation slots := (method_slots model length_name).

  (* A dispatcher may implement the two branches with different
     descriptor lookups. The same target and lifetime protocols suffice
     for both. Each preparation contract is restricted to the
     corresponding key and the descriptor found under that key. *)
  Lemma implement_method_truth entry prepare_bool prepare_len call check release drop convert :
    forwards_truth slots runtime receiver
      (λ d, bool_binding (prepare_bool d) call check release drop)
      (λ d, length_binding maximum (prepare_len d) call drop convert) entry -∗
    (□ ∀ d, prepare_spec model runtime receiver captured bool_name d (prepare_bool d)) -∗
    (□ ∀ d, prepare_spec model runtime receiver captured length_name d (prepare_len d)) -∗
    target_call_spec model runtime hold captured [] call -∗
    target_drop_spec model runtime captured drop -∗
    boolean_check_spec protocol runtime hold check -∗
    boolean_drop_spec protocol runtime hold release -∗
    length_conversion_spec runtime hold maximum convert_length convert -∗
    generic_truth_spec slots (method_bool model protocol) (method_length model maximum convert_length)
      runtime receiver entry.
  Proof.
    iIntros "Hdispatch #Hbool #Hlen #Hcall #Hdrop #Hcheck #Hrelease #Hconvert".
    iApply (implement_truth with "Hdispatch [] []").
    - iIntros "!>" (d).
      iPoseProof (implement_bool_slot with "(Hbool) Hcall Hcheck Hrelease Hdrop") as "#Hslot".
      iIntros "!>" (p x w Hchoice) "Hp Hw".
      unfold truth_choice in Hchoice. injection Hchoice as Hchoice.
      iApply ("Hslot" $! p x w with "[] Hp Hw"). iPureIntro.
      by apply (proj1 (select_method_bool model length_name w x d)).
    - iIntros "!>" (d).
      iPoseProof (implement_length_slot with "(Hlen) Hcall Hdrop Hconvert") as "#Hslot".
      iIntros "!>" (p x w Hchoice) "Hp Hw".
      unfold truth_choice in Hchoice. injection Hchoice as Hchoice.
      iApply ("Hslot" $! p x w with "[] Hp Hw"). iPureIntro.
      by apply (proj2 (proj1 (select_method_length model length_name w x d) Hchoice)).
  Qed.
End Protocol.


Section Roots.
  Context `{Countable Id, !objectsG Σ Id}.
  Implicit Types (γ : object_names) (h : object_heap Id)
    (rs : gmultiset Id) (t : method_target Id).

  Lemma release_added γ h rs x :
    object_store γ h (rs ⊎ {[+ x +]}) -∗ root γ x ==∗ object_store γ h rs.
  Proof.
    iIntros "Hs Hx". iMod (root_release with "Hs Hx") as "Hs".
    have Heq : (rs ⊎ {[+ x +]}) ∖ {[+ x +]} = rs.
    { apply gmultiset_eq. intros y. rewrite multiplicity_difference multiplicity_disj_union. lia. }
    by rewrite Heq.
  Qed.

  (* The heap can differ from the one used by root_target. Retaining
     independent copies permits the callable, its argument and a result
     all to denote the same object. *)
  Lemma release_added_target γ h rs t :
    object_store γ h (add_target rs t) -∗ target_refs γ t ==∗ object_store γ h rs.
  Proof.
    iIntros "Hs [Hf Hx]". destruct t as [f [x|]].
    - iMod (release_added γ h (rs ⊎ {[+ f +]}) x with "Hs Hx") as "Hs".
      iApply (release_added with "Hs Hf").
    - iApply (release_added with "Hs Hf").
  Qed.
End Roots.
