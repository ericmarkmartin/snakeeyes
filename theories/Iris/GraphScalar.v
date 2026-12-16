From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects GraphEdit.
From SnakeEyes.Iris Require Import Contract Effects Methods Ownership Loan
  Realization GraphTransition GraphEdit ScalarLoan.

(* The counterpart of GraphAnswer for a scalar or unit result. A
   successful reply does not allocate a root. Raising still transfers
   one root to the indicator, even if the scalar encoding is ambiguous. *)
Section Replies.
  Context `{Countable Id, !objectsG Σ Id}.
  Context {W A B : Type} `{!ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable η : gname.
  Local Notation current := (edit_state γ heap η).
  Local Notation result := (api_result B Id).
  Variable reply : A -> W -> result * W.

  Definition scalar_answer := edit_step γ heap η
    (λ a w _, let r := reply a w in (r.1,r.2,pending r.1)) (λ _, None) (λ _, None).

  Lemma realize_scalar_answer : realizable scalar_answer.
  Proof. apply realize_edit. Qed.

  Lemma run_scalar_answer a w (Φ : result -> iProp Σ) :
    let r := reply a w in
    graph_edit (heap w) (heap r.2) -> available (heap r.2) (pending r.1) ->
    current w None -∗ (current r.2 (pending r.1) -∗ Φ r.1) -∗ run scalar_answer a Φ.
  Proof.
    iIntros (r Hg Hl) "Hw Hk". iApply (run_edit γ heap η
      (λ a w _, let r := reply a w in (r.1,r.2,pending r.1))
      (λ _, None) (λ _, None) a w None _ with "Hw []"); [done|done|done|done|].
    by iIntros "Hw _"; iApply "Hk".
  Qed.

  Lemma implement_scalar_answer (borrow : A -> iProp Σ) (action : A -> effect W B Id) :
    (forall a w, let r := reply a w in
      graph_edit (heap w) (heap r.2) /\ available (heap r.2) (pending r.1) /\
      action a w r.1 r.2) ->
    ⊢ loan_operation current borrow scalar action scalar_answer.
  Proof.
    intros Hok. iIntros "!>" (a w) "Ha Hw".
    destruct (Hok a w) as (Hg & He & Haction).
    iApply (run_scalar_answer a w _ Hg He with "Hw").
    iIntros "Hw". iExists (reply a w).2. iFrame.
    by destruct (reply a w).1.
  Qed.
End Replies.
