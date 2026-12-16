From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects GraphEdit.
From SnakeEyes.Iris Require Import Contract Methods Ownership OperatorPhase
  GraphTransition GraphEdit Realization.

(* An optional lookup transfers a root for a present result, or to
   the indicator on failure. A successful miss transfers neither. *)
Section Replies.
  Context `{Countable Id, !objectsG Σ Id}.
  Context {W A : Type} `{!ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable η : gname.
  Local Notation result := (api_result (option Id) Id).
  Local Notation current := (edit_state γ heap η).
  Local Notation optional := (accepted_ref (root γ)).
  Variable reply : A -> W -> result * W.

  Definition issued (out : result) := match out with Returned value => value | _ => None end.
  Definition owned (out : result) := match out with Returned value => value | Raised e => Some e end.
  Definition optional_answer := edit_step γ heap η
    (λ a w _, let r := reply a w in (r.1,r.2,pending r.1)) (λ _, None) issued.

  Lemma realize_optional : realizable optional_answer.
  Proof. apply realize_edit. Qed.

  Lemma run_optional a w (Φ : result -> iProp Σ) :
    let r := reply a w in
    graph_edit (heap w) (heap r.2) -> available (heap r.2) (owned r.1) ->
    current w None -∗ (current r.2 (pending r.1) -∗ success_refs optional r.1 -∗ Φ r.1) -∗
    run optional_answer a Φ.
  Proof.
    iIntros (r Hg Hl) "Hw Hk".
    iApply (run_edit γ heap η
      (λ a w _, let r := reply a w in (r.1,r.2,pending r.1))
      (λ _, None) issued a w None _ with "Hw []"); [done| | |done|].
    - change (available (heap r.2) (pending r.1)). by destruct r.1.
    - change (available (heap r.2) (issued r.1)). by destruct r.1.
    - iIntros "Hw Hx". iApply ("Hk" with "Hw"). cbn [fst snd].
      unfold r. by destruct (reply a w).1.
  Qed.
End Replies.
