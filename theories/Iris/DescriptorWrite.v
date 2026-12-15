From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Attributes Methods MethodChange AttributeWrite.
From SnakeEyes.Iris Require Import Contract Argument Effects Methods MethodInvocation LengthConversion
  OperatorPhase ItemCalls MethodChange CapturedMethod Ownership Attributes.

Section Descriptors.
  Context {Σ : gFunctors} `{Countable Id} {W Slot E : Type}.
  Variable model : write_protocol W Id Slot E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Local Notation attrs := (method_attrs (writer_methods model)).
  Local Notation arg := (Id * option Id)%type.
  Local Notation result := (api_result unit E).
  Local Notation entry := (binding Σ (arg * Id) result).
  Local Notation writer := (writing hold).
  Local Notation spec := (item_call_spec runtime writer hold no_loan).
  Local Notation tag := (λ (a : arg) name, selected_writer model a.1 name).
  Local Notation invoke key := (invocation_spec runtime hold (writer_method model key)).

  Definition change_spec family :=
    spec (λ a, python_change model family a.2 a.1).

  Lemma implement_python_change family set delete drop :
    invoke (setter_name family) set -∗ invoke (deleter_name family) delete -∗
    drop_value_spec runtime hold (release_write model) drop -∗
    change_spec family
      (chain_binding (change_call_binding set delete) (discard_call_binding drop)).
  Proof.
    exact (implement_change_status runtime hold (writer_method model (setter_name family))
      (writer_method model (deleter_name family)) (release_write model) set delete drop).
  Qed.

  (* Return a new reference to a selected Python descriptor before
     transferring control to its __set__ or __delete__ method. *)
  Definition setter_capture_spec (capture : binding Σ (arg * Id) (option Id)) : iProp Σ :=
    (□ ∀ a name w, writer a -∗ hold name -∗ runtime w None -∗
      run capture (a,name) (λ choice, ⌜choice = tag a name w⌝ ∗
        writer a ∗ hold name ∗ accepted_ref hold choice ∗ runtime w None))%I.

  Definition other_write_spec :=
    selected_item_spec runtime writer hold no_loan tag
      (λ a name, generic_set attrs a.1 name a.2) None.

  Definition generic_write_spec :=
    spec (λ a name, generic_set (with_setters model) a.1 name a.2).

  Variable change : entry.
  Variable drop : binding Σ Id unit.

  Definition descriptor_binding x value :=
    cleanup_binding (reindex_binding change (λ d, (d,value,x))) drop.

  Lemma run_descriptor d x value w :
    change_spec DescriptorReceiver change -∗
    drop_value_spec runtime hold (release_write model) drop -∗
    hold d -∗ writer (x,value) -∗ runtime w None -∗
    run_effect runtime (descriptor_binding x value) d
      (cleanup (release_write model) d (python_change model DescriptorReceiver value d x)) w
      (λ out _, writer (x,value) ∗ success_refs no_loan out).
  Proof.
    iIntros "#Hchange #Hdrop Hd [Hx Hv] Hw".
    iApply (release_captured with "Hdrop").
    iPoseProof ("Hchange" $! (d,value) x w with "[Hd Hv] Hx Hw") as "H"; first by iFrame.
    iApply (run_effect_wand with "H"). iIntros (out after _) "([Hd Hv] & Hx & Hr)". by iFrame.
  Qed.

  Definition generic_writer_binding (capture : binding Σ (arg * Id) (option Id))
      (other : entry) : entry.
  Proof.
    refine {| run := λ a Φ, run capture a (λ choice, match choice with
    | Some d => run (descriptor_binding a.1.1 a.1.2) d Φ
    | None => run other a Φ
    end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros ([d|]) "H"; by iApply (run_wand with "H Hk").
  Defined.

  Lemma implement_generic_write capture other :
    setter_capture_spec capture -∗ other_write_spec other -∗
    change_spec DescriptorReceiver change -∗
    drop_value_spec runtime hold (release_write model) drop -∗
    generic_write_spec (generic_writer_binding capture other).
  Proof.
    iIntros "#Hcapture #Hother #Hchange #Hdrop !>" ([x value] name w) "Ha Hname Hw".
    iApply (run_wand capture with "(Hcapture Ha Hname Hw)").
    iIntros ([d|]) "(%Hchoice & Ha & Hname & Hd & Hw)".
    - destruct (selected_writer_route model x name w d (eq_sym Hchoice))
        as (key & s & Hkey & Hroute & Hpython).
      iPoseProof (run_descriptor d x value w with "Hchange Hdrop Hd Ha Hw") as "H".
      iApply (run_wand (descriptor_binding x value) with "H").
      iIntros (out) "H". iDestruct "H" as (after Hstep) "[[Ha Hr] Hw]".
      iExists after. iFrame. iPureIntro.
      by apply (selected_descriptor model x name value w key d s _ _ Hkey Hroute Hpython).
    - iPoseProof ("Hother" $! (x,value) name w with "[] Ha Hname Hw")
        as "H"; first by iPureIntro; symmetry.
      iApply (run_wand other with "H"). iIntros (out) "H".
      iDestruct "H" as (after Hstep) "H". iExists after. iFrame. iPureIntro.
      by rewrite (other_setter model x name value w (eq_sym Hchoice)).
  Qed.
End Descriptors.

Section Graph.
  Context `{Countable Id, !objectsG Σ Id} {W Slot E : Type}.
  Variable model : write_protocol W Id Slot E.
  Variable γ : object_names.
  Local Notation attrs := (method_attrs (writer_methods model)).

  Lemma capture_writer_graph x name w roots :
    let h := graph attrs w in
    let value := selected_writer model x name w in
    object_store γ h roots ==∗
      object_store γ h (capture_roots roots value) ∗ accepted_ref (root γ) value.
  Proof.
    iIntros (h value) "Hs". unfold value.
    destruct (selected_writer model x name w) as [d|] eqn:Hchoice; last by iFrame.
    destruct (selected_writer_route _ _ _ _ _ Hchoice) as (key & s & _ & Hroute & _).
    iApply (root_setter γ h (ancestors attrs w) (descriptor attrs w) roots x key d s
      Hroute with "Hs").
  Qed.
End Graph.
