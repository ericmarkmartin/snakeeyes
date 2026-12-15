From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Length Integral Methods LengthConversion MethodIndex.
From SnakeEyes.Iris Require Import Contract Effects Methods LengthConversion.

(* One observation primitive suffices for both the input and the
   object returned by __index__. The two callers treat subclasses
   differently. *)
Inductive integer_view := NotInteger | ExactValue (n : Z) | SubclassValue (n : Z).

Section Validation.
  Context {Σ : gFunctors} {W Id E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable protocol : index_protocol W Id E.
  Local Notation ints := (numbers protocol).
  Local Notation drop := (release_index protocol).
  Local Notation indexed := (api_result (Id * Z) E).

  Definition observes_integer w obj observed :=
    match observed with
    | NotInteger => integer_payload ints w obj = None
    | ExactValue n => integer_payload ints w obj = Some n /\ exact_integer ints w obj
    | SubclassValue n => integer_payload ints w obj = Some n /\ ~exact_integer ints w obj
    end.

  Definition integer_view_spec (read : binding Σ Id integer_view) : iProp Σ :=
    (□ ∀ obj w, hold obj -∗ runtime w None -∗ run read obj (λ seen,
      ⌜observes_integer w obj seen⌝ ∗ hold obj ∗ runtime w None))%I.

  Definition invalid_index_spec (fail : binding Σ Id indexed) : iProp Σ :=
    (□ ∀ obj w, ⌜integer_payload ints w obj = None⌝ -∗ hold obj -∗ runtime w None -∗
      run_effect runtime fail obj (reject (invalid_index protocol obj)) w (λ _ _, hold obj))%I.

  Definition index_warning_spec (warn : binding Σ Id (api_result unit E)) : iProp Σ :=
    (□ ∀ obj w n, ⌜observes_integer w obj (SubclassValue n)⌝ -∗ hold obj -∗ runtime w None -∗
      run_effect runtime warn obj (warn_subclass protocol obj) w (λ out after,
        hold obj ∗ ⌜match out with Returned _ => integer_payload ints after obj = Some n
                  | Raised _ => True end⌝))%I.

  Definition validate_binding (read : binding Σ Id integer_view)
      (fail : binding Σ Id indexed) (warn : binding Σ Id (api_result unit E))
      (release : binding Σ Id unit) : binding Σ Id indexed.
  Proof.
    refine {| run := λ obj Φ, run read obj (λ seen,
      match seen with
      | NotInteger => run fail obj (λ out, run release obj (λ _, Φ out))
      | ExactValue n => Φ (Returned (obj, n))
      | SubclassValue n => run warn obj (λ out, match out with
          | Returned _ => Φ (Returned (obj, n))
          | Raised e => run release obj (λ _, Φ (Raised e))
          end)
      end) |}.
    iIntros (obj Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (seen) "H".
    destruct seen as [|n|n].
    - iApply (run_wand with "H"). iIntros (out) "H". iApply (run_wand with "H").
      iIntros (u) "H". by iApply "Hk".
    - by iApply "Hk".
    - iApply (run_wand with "H"). iIntros ([u|e]) "H"; first by iApply "Hk".
      iApply (run_wand with "H"). iIntros (u) "H". by iApply "Hk".
  Defined.

  Definition validate_index_spec (entry : binding Σ Id indexed) : iProp Σ :=
    (□ ∀ obj w, hold obj -∗ runtime w None -∗
      run_effect runtime entry obj (validate_index protocol obj) w
        (λ out _, success_refs (hold_index hold) out))%I.

  Lemma implement_validation read fail warn release :
    integer_view_spec read -∗ invalid_index_spec fail -∗ index_warning_spec warn -∗
    drop_value_spec runtime hold drop release -∗
    validate_index_spec (validate_binding read fail warn release).
  Proof.
    iIntros "#Hread #Hfail #Hwarn #Hdrop !>" (obj w) "Hv Hw".
    iApply (run_wand with "(Hread Hv Hw)"). iIntros (seen) "(%Hseen & Hv & Hw)".
    destruct seen as [|n|n].
    - iApply (run_wand with "(Hfail [//] Hv Hw)"). iIntros (out) "H".
      iDestruct "H" as (mid Hfail) "[Hv Hw]".
      destruct Hfail as (e & -> & Hfail).
      iApply (run_wand with "(Hdrop Hv Hw)"). iIntros (u) "H".
      iDestruct "H" as (after Hdrop) "Hw". iExists after. iFrame.
      iPureIntro. apply (proj2 (non_integer_index _ _ _ _ _ Hseen)).
      by exists e, mid.
    - destruct Hseen as [Hpayload Hexact].
      iExists w. iFrame. iPureIntro. by apply (proj2 (exact_index _ _ _ _ _ _ Hpayload Hexact)).
    - iApply (run_wand with "(Hwarn [//] Hv Hw)"). iIntros (out) "H".
      iDestruct "H" as (mid Hwarn) "([Hv %Himmutable] & Hw)".
      destruct Hseen as [Hpayload Hsub].
      destruct out as [[]|e].
      + iExists mid. iFrame. iPureIntro.
        apply (proj2 (subclass_index _ _ _ _ _ _ Hpayload Hsub)). by left.
      + iApply (run_wand with "(Hdrop Hv Hw)"). iIntros (u) "H".
        iDestruct "H" as (after Hdrop) "Hw". iExists after. iFrame.
        iPureIntro. apply (proj2 (subclass_index _ _ _ _ _ _ Hpayload Hsub)).
        right. by exists e, mid.
  Qed.
End Validation.


Section Dispatch.
  Context {Σ : gFunctors} `{Countable Id}.
  Context {W E Slot : Type}.
  Variable model : method_model W Id Slot E.
  Variable protocol : index_protocol W Id E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable captured : method_target Id -> iProp Σ.
  Local Notation attrs := (method_attrs model).
  Local Notation lookup := (find_special attrs index_name).
  Local Notation ints := (numbers protocol).
  Local Notation result := (api_result Id E).
  Local Notation indexed := (api_result (Id * Z) E).

  Definition index_receiver (p x : Id) := (⌜p = x⌝ ∗ hold x)%I.

  Definition index_method_spec (entry : binding Σ Id result) : iProp Σ :=
    (□ ∀ value w, ⌜integer_payload ints w value = None⌝ -∗ hold value -∗ runtime w None -∗
      run_effect runtime entry value (call_index model protocol value) w
        (λ out _, hold value ∗ success_refs hold out))%I.

  Lemma implement_index_method entry prepare call drop fallback :
    forwards_to_handler runtime index_receiver lookup
      (λ d, method_binding (prepare d) call drop) fallback entry -∗
    (□ ∀ d, prepare_spec model runtime index_receiver captured index_name d (prepare d)) -∗
    target_call_spec model runtime hold captured [] call -∗
    target_drop_spec model runtime captured drop -∗
    selected_spec runtime index_receiver lookup None
      (missing_action (missing_index protocol)) fallback -∗
    index_method_spec entry.
  Proof.
    iIntros "#Hdispatch #Hprepare #Hcall #Hdrop #Hmissing !>" (v w _) "Hv Hw".
    iApply ("Hdispatch" $! v v w with "[Hv] Hw"); first by iFrame.
    iIntros "Hv Hw". rewrite /selected_handler. destruct (lookup w v) as [d|] eqn:Hselected.
    - iPoseProof (run_selected_method model runtime index_receiver hold captured index_name d []
        (prepare d) call drop v v w Hselected with "(Hprepare) Hcall Hdrop Hv [] Hw")
        as "H"; first done.
      iApply (run_wand with "H"). iIntros (out) "H".
      iDestruct "H" as (after Hcall) "(([_ Hv] & _ & Hout) & Hw)".
      iExists after. iFrame. iPureIntro. eapply Dispatch; eassumption.
    - iApply (run_wand with "(Hmissing [//] Hv Hw)"). iIntros (out) "H".
      iDestruct "H" as (after Hcall) "[[_ Hv] Hw]".
      destruct Hcall as (e & -> & Hmissing).
      iExists after. iFrame. iPureIntro. eapply Missing; eassumption.
  Qed.

  (* On an existing integer, acquire a second independent hold. There
     is no call to a user override. *)
  Definition index_retain_spec (retain : binding Σ Id unit) : iProp Σ :=
    (□ ∀ obj w n, ⌜integer_payload ints w obj = Some n⌝ -∗
       hold obj -∗ runtime w None -∗ run retain obj (λ _,
         hold obj ∗ hold obj ∗ runtime w None))%I.

  Definition acquire_binding (read : binding Σ Id integer_view) (retain : binding Σ Id unit)
      (call : binding Σ Id result) (validate : binding Σ Id indexed) : binding Σ Id indexed.
  Proof.
    refine {| run := λ value Φ, run read value (λ seen,
      match seen with
      | NotInteger => run (chain_binding call validate) value Φ
      | ExactValue n | SubclassValue n => run retain value (λ _, Φ (Returned (value, n)))
      end) |}.
    iIntros (value Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (seen) "H".
    destruct seen as [|n|n].
    - by iApply (run_wand with "H Hk").
    - iApply (run_wand with "H"). iIntros (u) "H". by iApply "Hk".
    - iApply (run_wand with "H"). iIntros (u) "H". by iApply "Hk".
  Defined.

  Lemma implement_method_index read retain call validate :
    integer_view_spec runtime hold protocol read -∗ index_retain_spec retain -∗
    index_method_spec call -∗ validate_index_spec runtime hold protocol validate -∗
    acquire_index_spec runtime hold (method_index model protocol)
      (acquire_binding read retain call validate).
  Proof.
    iIntros "#Hread #Hretain #Hcall #Hvalidate !>" (v w) "Hv Hw".
    iApply (run_wand with "(Hread Hv Hw)"). iIntros (seen) "(%Hseen & Hv & Hw)".
    destruct seen as [|n|n].
    - change (integer_payload ints w v = None) in Hseen.
      rewrite /method_index Hseen.
      iApply (run_chain runtime _ validate v (call_index model protocol v) (validate_index protocol)
        w _ (λ out _, hold v ∗ success_refs (hold_index hold) out)%I with "(Hcall [//] Hv Hw) []").
      + iIntros (e after _) "[$ _]".
      + iIntros (obj mid _) "[Hv Hobj] Hw".
        iApply (run_effect_frame with "Hv (Hvalidate Hobj Hw)").
    - destruct Hseen as [Hn _].
      iApply (run_wand with "(Hretain [//] Hv Hw)"). iIntros (u) "(Hv & Hnew & Hw)".
      iExists w. iFrame. iPureIntro. by apply (proj2 (integer_index _ _ _ _ _ _ _ Hn)).
    - destruct Hseen as [Hn _].
      iApply (run_wand with "(Hretain [//] Hv Hw)"). iIntros (u) "(Hv & Hnew & Hw)".
      iExists w. iFrame. iPureIntro. by apply (proj2 (integer_index _ _ _ _ _ _ _ Hn)).
  Qed.

  (* Compose the three primitive checks with the shared converter used
     by both size and truth. The release operation is common to the
     borrowed input, invalid index results and validated integers. *)
  Lemma implement_method_conversion maximum fault read retain call fail warn release report :
    integer_view_spec runtime hold protocol read -∗ index_retain_spec retain -∗
    index_method_spec call -∗ invalid_index_spec runtime hold protocol fail -∗
    index_warning_spec runtime hold protocol warn -∗
    drop_value_spec runtime hold (release_index protocol) release -∗
    length_fault_spec runtime maximum fault report -∗
    length_conversion_spec runtime hold maximum (method_conversion model protocol maximum fault)
      (conversion_binding maximum
        (acquire_binding read retain call (validate_binding read fail warn release)) release report).
  Proof.
    iIntros "#Hread #Hretain #Hcall #Hfail #Hwarn #Hrelease Hreport".
    iApply (implement_length_conversion with "[] Hrelease Hreport").
    iApply (implement_method_index with "Hread Hretain Hcall []").
    iApply (implement_validation with "Hread Hfail Hwarn Hrelease").
  Qed.
End Dispatch.
