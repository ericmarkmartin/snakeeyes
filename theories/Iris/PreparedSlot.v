From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Dispatch PreparedSlot.
From SnakeEyes.Iris Require Import Contract Effects Argument.

Section Slot.
  Context {Σ : gFunctors} {W P O S A E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : P -> O -> iProp Σ.
  Variable lookup : W -> O -> option S.
  Variable missing : O -> W -> E -> W -> Prop.
  Variable invoke : S -> O -> effect W A E.
  Local Notation operation := (binding Σ P (api_result A E)).

  Definition slot_read_spec (read : binding Σ P (option S)) : iProp Σ :=
    (□ ∀ p x w, receiver p x -∗ runtime w None -∗ run read p
      (λ choice, ⌜choice = lookup w x⌝ ∗ receiver p x ∗ runtime w None))%I.

  Definition slot_binding (read : binding Σ P (option S))
      (handlers : S -> operation) (absent : operation) : operation.
  Proof.
    refine {| run := λ p Φ, run read p (λ choice, match choice with
      | Some s => run (handlers s) p Φ
      | None => run absent p Φ
      end) |}.
    iIntros (p Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros ([s|]) "H"; by iApply (run_wand with "H Hk").
  Defined.

  Lemma dispatch_slot read handlers absent :
    slot_read_spec read -∗
    (□ ∀ s, selected_spec runtime receiver lookup (Some s) (invoke s) (handlers s)) -∗
    selected_spec runtime receiver lookup None (missing_action missing) absent -∗
    unary_spec runtime receiver (slot_call lookup missing invoke)
      (slot_binding read handlers absent).
  Proof.
    iIntros "#Hread #Hhandlers #Habsent".
    iApply (implement_dispatch runtime receiver lookup missing invoke handlers absent
      with "[] Hhandlers Habsent").
    iIntros "!>" (p x w Φ) "Hp Hw Hnext".
    iApply (run_wand read with "(Hread Hp Hw)"). iIntros (choice) "(-> & Hp & Hw)".
    rewrite /selected_handler. destruct (lookup w x); by iApply ("Hnext" with "Hp Hw").
  Qed.
End Slot.

Section Prepared.
  Context {Σ : gFunctors} {W P O S A E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : P -> O -> iProp Σ.
  Variable lookup : W -> O -> option S.
  Variable ready : W -> O -> bool.
  Variable prepare : O -> effect W unit E.
  Variable missing : O -> W -> E -> W -> Prop.
  Variable invoke : S -> O -> effect W A E.
  Local Notation operation := (binding Σ P (api_result A E)).
  Local Notation init := (binding Σ P (api_result unit E)).
  Local Notation route := (resolve lookup ready).

  Definition prepare_spec (start : init) : iProp Σ :=
    (□ ∀ p x w, ⌜lookup w x = None⌝ -∗ ⌜ready w x = false⌝ -∗
      receiver p x -∗ runtime w None -∗
      run_effect runtime start p (prepare x) w (λ _ _, receiver p x))%I.

  Definition retry_binding (start : init) (retry : operation) : operation :=
    dependent_binding (λ p, chain_binding start (reindex_binding retry (λ _ : unit, p))).

  Definition dispatch_handler (handlers : S -> operation) (start : init)
      (retry : operation) (choice : prepared_slot S) : operation :=
    match choice with
    | Existing s => handlers s
    | Initialize => retry_binding start retry
    end.

  Lemma run_prepare start retry :
    prepare_spec start -∗ unary_spec runtime receiver (slot_call lookup missing invoke) retry -∗
    selected_spec runtime receiver route (Some Initialize)
      (prepared_handler lookup prepare missing invoke Initialize) (retry_binding start retry).
  Proof.
    iIntros "#Hstart #Hretry !>" (p x w Hroute) "Hp Hw".
    apply unready in Hroute as [Hnone Hready].
    iApply (run_chain runtime start (reindex_binding retry (λ _ : unit, p)) p (prepare x)
      (λ _, slot_call lookup missing invoke x) w _ (λ _ _, receiver p x)
      with "(Hstart [//] [//] Hp Hw) [] []").
    - by iIntros (e after _) "Hp".
    - iIntros ([] mid _) "Hp Hw". by iApply ("Hretry" with "Hp Hw").
  Qed.

  Lemma implement_prepared inspect start read handlers fallback :
    slot_read_spec runtime receiver route inspect -∗ prepare_spec start -∗
    slot_read_spec runtime receiver lookup read -∗
    (□ ∀ s, selected_spec runtime receiver lookup (Some s) (invoke s) (handlers s)) -∗
    selected_spec runtime receiver lookup None (missing_action missing) fallback -∗
    unary_spec runtime receiver (prepared_call lookup ready prepare missing invoke)
      (slot_binding inspect
        (dispatch_handler handlers start (slot_binding read handlers fallback)) fallback).
  Proof.
    iIntros "#Hinspect #Hstart #Hread #Hhandlers #Hfallback".
    iPoseProof (dispatch_slot runtime receiver lookup missing invoke
      with "Hread Hhandlers Hfallback") as "#Hretry".
    iApply (dispatch_slot runtime receiver route missing
      (prepared_handler lookup prepare missing invoke) with "Hinspect [] []").
    - iIntros "!>" ([s|]); last by iApply (run_prepare with "Hstart Hretry").
      iIntros "!>" (p x w Hroute) "Hp Hw". apply found in Hroute.
      by iApply ("Hhandlers" with "[//] Hp Hw").
    - iIntros "!>" (p x w Hroute) "Hp Hw". apply absent in Hroute as [Hnone _].
      by iApply ("Hfallback" with "[//] Hp Hw").
  Qed.
End Prepared.
