From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects GraphEdit.
From SnakeEyes.Iris Require Import Contract Effects Ownership Methods RootedOperation
  Realization GraphTransition GraphEdit.

Section Replies.
  Context `{Countable Id, !objectsG Σ Id}.
  Context {W : Type} `{!ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable η : gname.
  Local Notation result := (api_result Id Id).
  Local Notation current := (edit_state γ heap η).

  Definition result_id (out : result) := match out with Returned x | Raised x => x end.
  Definition success_id (out : result) := match out with Returned x => Some x | _ => None end.

  (* An object result transfers one root to the caller. A failure
     transfers one to the exception indicator, after the same edit. *)
  Definition graph_answer {A} (reply : A -> W -> result * W) :=
    edit_step γ heap η (λ a w _, let r := reply a w in (r.1,r.2,pending r.1))
      (λ _, None) success_id.

  Lemma realize_answer {A} (reply : A -> W -> result * W) :
    realizable (graph_answer reply).
  Proof. apply realize_edit. Qed.

  Lemma run_answer {A} (reply : A -> W -> result * W) a w (Φ : result -> iProp Σ) :
    let r := reply a w in
    graph_edit (heap w) (heap r.2) -> live (heap r.2) (result_id r.1) ->
    current w None -∗ (current r.2 (pending r.1) -∗ success_refs (root γ) r.1 -∗ Φ r.1) -∗
    run (graph_answer reply) a Φ.
  Proof.
    iIntros (r Hg Hl) "Hw Hk". change (live (heap r.2) (result_id r.1)) in Hl.
    iApply (run_edit γ heap η
      (λ a w _, let r := reply a w in (r.1,r.2,pending r.1))
      (λ _, None) success_id a w None _ with "Hw []"); [done| | |done|].
    - change (available (heap r.2) (pending r.1)). by destruct r.1.
    - change (available (heap r.2) (success_id r.1)). by destruct r.1.
    - iIntros "Hw Hx". iApply ("Hk" with "Hw"). cbn [fst snd].
      unfold r. by destruct (reply a w).1.
  Qed.

  Lemma implement_answer (reply : Id -> W -> result * W) (action : Id -> effect W Id Id) :
    (forall x w, live (heap w) x -> let r := reply x w in
      graph_edit (heap w) (heap r.2) /\ live (heap r.2) (result_id r.1) /\ action x w r.1 r.2) ->
    ⊢ rooted_operation current (root γ) action (graph_answer reply).
  Proof.
    intros Hok. iIntros "!>" (x w) "Hx Hw". iDestruct (edit_root with "Hw Hx") as %Hl.
    destruct (Hok x w Hl) as (Hg & Hr & Ha).
    iApply (run_answer reply x w _ Hg Hr with "Hw").
    iIntros "Hw Hout". iExists (reply x w).2. by iFrame.
  Qed.
End Replies.
