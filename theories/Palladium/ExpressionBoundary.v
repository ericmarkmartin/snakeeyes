From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects.
From SnakeEyes.Iris Require Import Contract Effects Ownership Reference RootList Size Methods.
From SnakeEyes.Palladium Require Import Language Execution Binding Expression ExpressionEffects
  ExpressionOwnership.

(* Multi-argument version of transition_binding. The half-token pins
   the source world and the actual successor chosen by the machine.
   The entry requires progress and a continuation for every successor. *)
Section Boundary.
  Context {W Id A R : Type} `{!ghost_varG Σ (machine_state W Id)}.
  Variable action : A -> effect W R Id.
  Variable δ : gname.
  Local Notation token := (machine_token (W := W) (Id := Id) δ).

  Definition operation_entry : binding Σ A (api_result R Id).
  Proof.
    refine {| run := λ arg Φ, (∃ w, token (w,None) ∗
      ⌜∃ r after, action arg w r after⌝ ∗
      ∀ r after, ⌜action arg w r after⌝ -∗ token (after,pending r) ==∗ Φ r)%I |}.
    iIntros (arg Φ Ψ) "H Hpost". iDestruct "H" as (w) "(Ht & %Hen & H)".
    iExists w. iFrame "Ht". iSplit; first done.
    iIntros (r after Ha) "Ht". iMod ("H" with "[//] Ht") as "H".
    iModIntro. by iApply "Hpost".
  Defined.
End Boundary.

Section Loans.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation core := (graph_runtime heap γ id extra).
  Local Notation refs := (list_roots γ).

  (* Hiding the private ledger recovers the ordinary graph interface.
     The held occurrences are still counted, including equal inputs. *)
  Definition private_roots : root_policy Σ W Id := λ w err _, extra w err.
  Local Notation frame := (protected_frame γ heap private_roots).

  Lemma reverse_loans held :
    refs (rev held) ⊣⊢ refs held.
  Proof.
    induction held as [|x held IH]; first done.
    cbn [rev]. rewrite list_roots_app IH (list_roots_cons γ x held).
    by rewrite /list_roots big_sepL_singleton comm.
  Qed.

  Lemma recover_ledger held w err rs :
    object_store γ (heap w) rs -∗ extra w err -∗ refs held -∗ frame held w err.
  Proof.
    iIntros "Hstore Hextra Hrefs".
    iDestruct (list_roots_included with "Hstore Hrefs") as %Hsub.
    rewrite /protected_frame. iFrame "Hrefs".
    iExists (rs ∖ list_to_set_disj held). iFrame "Hextra".
    by replace ((rs ∖ list_to_set_disj held) ⊎ list_to_set_disj held) with rs by multiset_solver.
  Qed.

  Lemma expose_ledger held w :
    frame held w None ⊣⊢ core w None ∗ refs held.
  Proof.
    iSplit.
    - iIntros "[H $]". iDestruct "H" as (rs) "[Hstore Hextra]".
      iFrame "Hextra". iExists _. by iFrame.
    - iIntros "[[H Hextra] Hrefs]". iDestruct "H" as (rs) "[Hstore _]".
      by iApply (recover_ledger with "Hstore Hextra Hrefs").
  Qed.

  Lemma finish_loan (out : api_result Id Id) held after :
    core after (pending out) -∗ refs held -∗ success_refs (root γ) out -∗
    frame (result_roots (tagged_exit ObjectValue out) ++ held) after (pending out).
  Proof.
    iIntros "[H Hextra] Hheld Hr". iDestruct "H" as (rs) "[Hstore He]".
    iApply (recover_ledger with "Hstore Hextra").
    destruct out as [y|e]; rewrite /= list_roots_cons; by iFrame.
  Qed.

  Context `{!ghost_varG Σ (machine_state W Id)}.
  Variable A : Type.
  Variable action : A -> effect W Id Id.
  Local Notation value := (lift_value ObjectValue).

  (* Borrow the actual consumed operands from the temporary stack.
     A shared spec for this binding supplies the choice-independent
     update. Neither a single successful witness nor a postcondition
     for an unrelated binding is sufficient. *)
  Theorem support_from_entry args rest arg w :
    (∀ δ, refs args -∗ physical δ core w None -∗
      run_effect (physical δ core) (operation_entry action δ) arg (action arg) w
        (λ r _, refs args ∗ success_refs (root γ) r)) ->
    ⊢ supports_expression γ heap private_roots (rev args ++ rest) w (value (action arg)).
  Proof.
    intros Hspec. rewrite /supports_expression expose_ledger list_roots_app reverse_loans.
    iIntros "[Hcore [Hargs Hrest]]".
    iMod (ghost_var_alloc (w,(None : option Id))) as (δ) "[Ht Hu]".
    iDestruct (Hspec δ with "Hargs [$Hcore $Hu]") as (start) "(Hu & %Hprogress & Hrun)".
    iDestruct (ghost_var_agree with "Ht Hu") as %[= <-].
    iModIntro. iSplit.
    - iPureIntro. destruct Hprogress as (r & after & Hr).
      exists (tagged_exit ObjectValue r), after. apply lift_value_exact. by exists r.
    - iIntros (r after Hr). apply lift_value_exact in Hr as (out & Ha & ->).
      iMod (ghost_var_update_halves (after,pending out) with "Ht Hu") as "[Ht Hu]".
      iMod ("Hrun" $! out after with "[//] Hu") as "H".
      iDestruct "H" as (actual _) "([Hargs Hr] & Hu & Hcore)".
      iDestruct (ghost_var_agree with "Ht Hu") as %[= <-].
      iModIntro. have Hpending : pending (tagged_exit ObjectValue out) = pending out
        by destruct out. rewrite Hpending.
      iApply (finish_loan with "Hcore [Hargs Hrest] Hr").
      by rewrite list_roots_app reverse_loans; iFrame.
  Qed.
End Loans.
