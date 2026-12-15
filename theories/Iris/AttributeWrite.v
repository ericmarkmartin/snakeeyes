From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Mutation AttributeWrite.
From SnakeEyes.Iris Require Import Contract Effects Argument ItemCalls LengthConversion
  CapturedMethod WriteLoan.

Section Writes.
  Context {Σ : gFunctors} `{Countable Id} {W Slot E : Type}.
  Variable model : write_protocol W Id Slot E.
  Variable base : write_model W Id E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Local Notation arg := (Id * option Id)%type.
  Local Notation result := (api_result unit E).
  Local Notation entry := (binding Σ (arg * Id) result).
  Local Notation writer := (writing hold).
  Local Notation tag := (write_choice model).
  Local Notation step := (write_path model).
  Local Notation selected := (selected_item_spec runtime writer hold no_loan tag).
  Local Notation release := (release_write model).
  Local Notation available := (λ (a : arg) (_ : Id) w, write_slots base w a.1 SetAttribute).
  Local Notation interned_spec :=
    (item_call_spec runtime writer hold no_loan (write_interned model)).

  Definition writer_branches (python generic other : entry) choice :=
    match choice with PythonWriter => python | InstanceWriter => generic | OtherWriter => other end.

  (* Test which implementation to use in the world left by interning.
     The generic instance path can impose its own type preconditions. *)
  Lemma implement_writer choose python generic other :
    item_choice_spec runtime writer hold tag choose -∗
    selected (step PythonWriter) PythonWriter python -∗
    selected (step InstanceWriter) InstanceWriter generic -∗
    selected (step OtherWriter) OtherWriter other -∗
    interned_spec (item_selection choose (writer_branches python generic other)).
  Proof.
    iIntros "#Hchoose #Hpython #Hgeneric #Hother".
    iApply (implement_selection runtime writer hold no_loan tag step with "Hchoose []").
    iIntros "!>" (route). destruct route; [iExact "Hpython"|iExact "Hgeneric"|iExact "Hother"].
  Qed.

  (* The caller's original name survives interning. The additional root
     can be an alias or a different exact string with the same text. *)
  Definition intern_spec (acquire : binding Σ Id Id) : iProp Σ :=
    (□ ∀ original w, ⌜is_unicode base w original⌝ -∗ hold original -∗ runtime w None -∗
      run acquire original (λ name, ∃ mid, ⌜intern_argument model original w name mid⌝ ∗
        hold original ∗ hold name ∗ runtime mid None))%I.

  Definition intern_binding (acquire : binding Σ Id Id) (call : entry)
      (drop : binding Σ Id unit) : entry.
  Proof.
    refine {| run := λ a Φ, run acquire a.2 (λ name,
      run (cleanup_binding (reindex_binding call (λ n, (a.1,n))) drop) name Φ) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros (name) "H". by iApply (run_wand with "H Hk").
  Defined.

  Lemma run_interned acquire call drop a original w :
    is_unicode base w original ->
    intern_spec acquire -∗ interned_spec call -∗ drop_value_spec runtime hold release drop -∗
    writer a -∗ hold original -∗ runtime w None -∗
    run_effect runtime (intern_binding acquire call drop) (a,original)
      (attribute_write model a.1 original a.2) w (λ _ _, writer a ∗ hold original).
  Proof.
    iIntros (Hunicode) "#Hacquire #Hcall #Hdrop Ha Hkey Hw".
    iApply (run_wand acquire with "(Hacquire [//] Hkey Hw)"). iIntros (name) "H".
    iDestruct "H" as (mid Hname) "(Horiginal & Hname & Hw)".
    iAssert (run_effect runtime call (a,name) (write_interned model a name) mid
      (λ _ _, hold name ∗ writer a))%I with "[Ha Hname Hw]" as "H".
    { iApply (run_effect_wand with "(Hcall Ha Hname Hw)"). iIntros (out after _) "(Ha & Hk & _)".
      by iFrame. }
    iPoseProof (release_captured runtime hold release
      (reindex_binding call (λ n, (a,n))) drop name (write_interned model a name)
      mid (λ _, writer a) with "Hdrop H") as "H".
    iApply (run_wand (cleanup_binding (reindex_binding call (λ n, (a,n))) drop) with "H").
    iIntros (out) "H". iDestruct "H" as (after Hstep) "[Ha Hw]".
    iExists after. iFrame. iPureIntro. exists name, mid. by destruct a.
  Qed.

  Definition missing_write_spec (absent : entry) : iProp Σ :=
    (□ ∀ a name w, ⌜is_unicode base w name⌝ -∗ ⌜available a name w = false⌝ -∗
      writer a -∗ hold name -∗ runtime w None -∗
      run_effect runtime absent (a,name) (write_call base AttrWrite a.1 name a.2) w
        (λ _ _, writer a ∗ hold name))%I.

  Lemma implement_attribute_write check absent acquire call drop :
    item_choice_spec runtime writer hold available check -∗ missing_write_spec absent -∗
    intern_spec acquire -∗ interned_spec call -∗ drop_value_spec runtime hold release drop -∗
    write_entry_spec (with_attribute_writes model base) AttrWrite runtime hold
      (item_selection check (λ has, if has then intern_binding acquire call drop else absent)).
  Proof.
    iIntros "#Hcheck #Habsent #Hacquire #Hcall #Hdrop !>" (a name w Hvalid) "Ha Hname Hw".
    iApply (run_wand check with "(Hcheck Ha Hname Hw)"). iIntros (b) "(-> & Ha & Hname & Hw)".
    destruct (write_slots base w a.1 SetAttribute) eqn:Hslot.
    - iPoseProof (run_interned acquire call drop a name w Hvalid
        with "Hacquire Hcall Hdrop Ha Hname Hw") as "H".
      iApply (run_wand (intern_binding acquire call drop) with "H"). iIntros (out) "H".
      iDestruct "H" as (after Hstep) "H". iExists after. iFrame.
      iPureIntro. by apply (attribute_write_exact _ _ _ _ _ _ _ _ Hslot).
    - iApply (run_wand absent with "(Habsent [//] [//] Ha Hname Hw)"). iIntros (out) "H".
      iDestruct "H" as (after Hstep) "H". iExists after. iFrame.
      iPureIntro. by apply (absent_writer_exact _ _ _ _ _ _ _ _ Hslot).
  Qed.
End Writes.
