From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result.
From SnakeEyes.Iris Require Import Contract Ownership Size RootList.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing
  ReturnObject ReturnTyping FrameLink FrameTyping Decision DecisionWP DecisionObject.

(* Sequential composition at a decision boundary. The caller receives
   the returned root as its only local, or propagates an error with
   the original indicator. Its machine token must describe the world
   actually delivered. No new object store is initialized. *)
Section Caller.
  Context {W Slot F Label : Type} `{Countable Id, !objectsG Σ Id,
    !ghost_varG Σ (machine_state W Id), !ghost_varG Σ (machine_state (result_world W Id) Id)}.
  Variable m : runtime_model W Id Slot F.
  Variable ask : Label -> runtime_action W Id bool.
  Variable γ : object_names.
  Variable δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation core := (graph_runtime heap γ id extra).
  Local Notation typed_tree := (object_decision_typed m ask γ δ heap extra).
  Implicit Types (P : W -> api_result Id Id -> iProp Σ) (Q : postcondition Σ W Id).

  Definition decision_caller_typed Γ zs tree next Q :=
    Γ ≠ [] ∧ ∃ P, typed_tree Γ zs tree P ∧
      (∀ w y ε, core w None -∗ P w (Returned y) -∗
        caller_ready m γ ε heap extra next Q w y) ∧
      (∀ w e, P w (Raised e) -∗ Q w (Raised e)).

  Context `{!invGS Σ}.

  Definition caller_transfer next Q status :=
    (∃ after r, ⌜status = result_status r⌝ ∗
      machine_token δ ((after,result_channel r),pending_error r) ∗
      (∀ ε, machine_token ε (after,pending_error r) -∗
        program_wp m ε (start_caller r next) (returns γ ε heap extra Q)))%I.

  Theorem decision_caller_wp Γ zs tree next Q w :
    decision_caller_typed Γ zs tree next Q ->
    list_roots γ (names Γ) -∗ evidence Γ w -∗
    machine_token δ ((w,None),None) -∗ core w None -∗
    decision_wp (return_model m) (result_query ask) δ (enter (names Γ) zs tree)
      (caller_transfer next Q).
  Proof.
    iIntros ([Hne [P [Htree [Hnext Herror]]]]) "Hroots HE Ht Hw".
    iPoseProof (object_decision_wp m ask γ δ heap extra Γ zs tree P w Hne Htree
      with "Hroots HE Ht Hw") as "H".
    iApply (decision_wand with "H"). iIntros (status) "H".
    iDestruct "H" as (after r ->) "(Ht & Hw & Hr & HP)".
    iExists after, r. iFrame "Ht". iSplit; first done.
    iIntros (ε) "Hu". destruct r as [y|e].
    - iDestruct (Hnext after y ε with "Hw HP") as (Δ Hnames Htyped) "[Hw HE]".
      rewrite /start_caller -Hnames. iApply (typed_sound _ _ _ _ _ _ _ _ Htyped after).
      rewrite /frame Hnames /list_roots big_sepL_singleton. by iFrame.
    - iApply program_finished. iExists after. iFrame "Hu Hw". by iApply Herror.
  Qed.
End Caller.
