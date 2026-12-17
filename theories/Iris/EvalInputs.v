From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Evaluation CacheProgram ExpressionRun.
From SnakeEyes.Iris Require Import Ownership Collection OperatorPhase Loan CountedTransition
  RegisteredStart.

Section Inputs.
  Context {Σ : gFunctors} {O : Type}.
  Variable hold : O -> iProp Σ.

  Definition resources env :=
    (hold (compiled env) ∗ hold (global_dict env) ∗ accepted_ref hold (local_map env))%I.

  (* A null locals argument reuses globals without demanding a second
     occurrence. Supplying the same handle twice is a different loan. *)
  Lemma default_resources x : resources (ExpressionRun.defaults x) ⊣⊢ pair_loan hold hold x.
  Proof. by rewrite /resources /ExpressionRun.defaults /= right_id. Qed.
End Inputs.

Section Bootstrap.
  Context `{Countable Id}.

  Definition occurrences (env : environment Id) :=
    register ({[+ compiled env +]} ⊎ {[+ global_dict env +]}) (local_map env).

  Lemma additional_local co g x :
    occurrences (Env co g (Some x)) = occurrences (Env co g None) ⊎ {[+ x +]}.
  Proof. done. Qed.

  Context {S : Type} `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable pool : object_heap Id.
  Local Notation facts γ := (group_facts γ (records pool)).
  Local Notation store γ η := (CountedTransition.counted γ pool η).

  Lemma start s env :
    heap_closed pool -> rooted pool (occurrences env) ->
    ⊢ |==> ∃ γ η, facts γ ∗ resources (root γ) env ∗ store γ η s (occurrences env) None.
  Proof.
    iIntros (Hclosed Hroot).
    iMod (start_counted pool s _ Hclosed Hroot) as (γ η) "(Hfacts & _ & Hroots & Hs)".
    iModIntro. iExists γ,η. iFrame "Hfacts Hs".
    destruct env as [co g [x|]]; iEval (rewrite /occurrences /register /=
      !big_sepMS_disj_union !big_sepMS_singleton) in "Hroots".
    - iDestruct "Hroots" as "[[$ $] $]".
    - iDestruct "Hroots" as "[$ $]".
  Qed.
End Bootstrap.
