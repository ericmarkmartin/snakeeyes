From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Evaluation VectorArguments Interop.
From SnakeEyes.Iris Require Import Contract Effects Methods Interop.
From SnakeEyes.Palladium Require Import ParameterPlan ParameterCall.

Section Ownership.
  Context {Σ : gFunctors} {W Id Frame Native : Type}.
  Variable runtime : W -> option Id -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable tm : text_model W Id Id.
  Variable declaration : W -> Id -> parameter_layout -> list Id -> Prop.
  Variable report : call_packet Id -> W -> Id -> W -> Prop.
  Variable m : call_semantics W Id Id Frame Native.
  Local Notation good := (packet_valid tm declaration).
  Local Notation refs := (positional_refs hold).
  Local Notation result := (api_result Id Id).
  Local Notation entry := (binding Σ (Id * list Id) result).
  Local Notation service := (binding Σ (call_packet Id) Id).

  Definition packet_loans q :=
    let inputs := packet_args q in
    (hold (packet_function q) ∗ refs (vector_keys (arguments inputs)) ∗
      refs (parameter_values inputs))%I.

  Lemma plan_loans q xs spare :
    packet_plan q = Some (xs,spare) ->
    packet_loans q ⊣⊢ hold (packet_function q) ∗
      refs (vector_keys (arguments (packet_args q))) ∗ refs xs ∗ refs spare.
  Proof.
    intros [_ Hperm]%argument_plan_exact.
    by rewrite /packet_loans /positional_refs Hperm big_sepL_app.
  Qed.

  Definition report_spec (error : service) : iProp Σ :=
    (□ ∀ q w, ⌜good w q ∧ packet_plan q = None⌝ -∗ packet_loans q -∗ runtime w None -∗
      run error q (λ e, packet_loans q ∗ ∃ u, ⌜report q w e u⌝ ∗ runtime u (Some e)))%I.

  Definition prepare_binding (error : service) :
      binding Σ (call_packet Id) (api_result (Id * list Id) Id).
  Proof.
    refine {| run := λ q Φ,
      match packet_plan q with
      | Some (xs,_) => Φ (Returned (packet_function q,xs))
      | None => run error q (λ e, Φ (Raised e))
      end |}.
    iIntros (q Φ Ψ) "H Hk". destruct (packet_plan q) as [[xs rest]|].
    - by iApply "Hk".
    - iApply (run_wand with "H"). iIntros (e) "He". by iApply "Hk".
  Defined.

  Lemma run_prepare error q w :
    good w q ->
    report_spec error -∗ packet_loans q -∗ runtime w None -∗
    run_effect runtime (prepare_binding error) q (prepare_packet report q) w
      (λ _ _, packet_loans q).
  Proof.
    iIntros (Hgood) "#Herror Hrefs Hw". rewrite /run_effect /prepare_binding /prepare_packet /=.
    destruct (packet_plan q) as [[xs rest]|] eqn:Hplan.
    - iExists w. by iFrame.
    - iApply (run_wand error with "(Herror [] Hrefs Hw)"); first done.
      iIntros (e) "[Hrefs Herr]". iDestruct "Herr" as (u He) "Hu".
      iExists u. iFrame. iPureIntro. by exists e.
  Qed.

  Definition parameter_binding (error : service) (invoke : entry) :=
    chain_binding (prepare_binding error) invoke.

  Definition parameter_spec (b : binding Σ (call_packet Id) result) : iProp Σ :=
    (□ ∀ q w, ⌜good w q⌝ -∗ packet_loans q -∗ runtime w None -∗
      run_effect runtime b q (parameter_call report m q) w
        (λ out _, packet_loans q ∗ success_refs hold out))%I.

  (* The adapter holds the keyword names and every unused default
     during dispatch. It lends the ordered values to the ordinary
     call protocol and reconstructs the original inputs on both exits. *)
  Theorem implement_parameters error invoke :
    report_spec error -∗ call_spec m runtime hold invoke -∗
    parameter_spec (parameter_binding error invoke).
  Proof.
    iIntros "#Herr #Hcall !>" (q w Hgood) "Hrefs Hw".
    iPoseProof (run_prepare _ _ _ Hgood with "Herr Hrefs Hw") as "Hprep".
    iApply (run_chain with "Hprep").
    - by iIntros (e u _) "$".
    - iIntros ([fn xs] u Hstep) "Hrefs Hu".
      apply prepared_frame in Hstep as [-> [-> [rest Hplan]]].
      iEval (rewrite (plan_loans q xs rest Hplan)) in "Hrefs".
      iDestruct "Hrefs" as "(Hf & Hkeys & Hargs & Hrest)".
      iApply (run_effect_wand with "(Hcall Hf Hargs Hu)").
      iIntros (out after _) "(Hf & Hargs & Hout)". rewrite (plan_loans q xs rest Hplan). by iFrame.
  Qed.
End Ownership.
