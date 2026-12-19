From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing VectorArguments Evaluation ExtendedStages.
From SnakeEyes.Iris Require Import Ownership Collection OperatorPhase CountedTransition
  RegisteredStart EvalInputs.

Section Inputs.
  Context {O : Type}.
  Definition one (slot : option O) := match slot with Some x => [x] | None => [] end.
  Definition slots (x : request O) :=
    let env := x.1 in let params := x.2 in
    [compiled env;global_dict env] ++ one (local_map env) ++
    vector_positional (arguments params) ++ interleave (vector_keywords (arguments params)) ++
    defaults params ++ one (keyword_defaults params) ++ one (closure params).

  Context {Σ : gFunctors}.
  Variable hold : O -> iProp Σ.

  (* This graph caller supplies one protected occurrence per live
     argument slot. Empty arrays and absent pointers cost no roots. *)
  Definition resources (x : request O) :=
    let params := x.2 in
    (EvalInputs.resources hold x.1 ∗
     ([∗ list] o ∈ vector_positional (arguments params),hold o) ∗
     ([∗ list] o ∈ interleave (vector_keywords (arguments params)),hold o) ∗
     ([∗ list] o ∈ defaults params,hold o) ∗
     accepted_ref hold (keyword_defaults params) ∗ accepted_ref hold (closure params))%I.

  Lemma slot_one slot :
    ([∗ list] o ∈ one slot,hold o) ⊣⊢ accepted_ref hold slot.
  Proof. destruct slot; [by rewrite /= right_id|done]. Qed.

  Lemma slot_resources x :
    ([∗ list] o ∈ slots x,hold o) ⊣⊢ resources x.
  Proof.
    rewrite /slots /resources /EvalInputs.resources !big_sepL_app !slot_one /=.
    iSplit; iIntros "H"; iDestruct "H" as "[Henv Hargs]".
    - iDestruct "Henv" as "[$ [$ _]]". iDestruct "Hargs" as "[$ $]".
    - iDestruct "Henv" as "[$ [$ $]]". by iFrame.
  Qed.
End Inputs.

Section Bootstrap.
  Context `{Countable Id}.
  Definition occurrences (x : request Id) : gmultiset Id := list_to_set_disj (slots x).

  Lemma rooted_exact pool x :
    rooted pool (occurrences x) ↔ Forall (live pool) (slots x).
  Proof.
    rewrite Forall_forall /rooted /occurrences.
    split; intros Hall y Hy; apply Hall; by apply elem_of_list_to_set_disj.
  Qed.

  Context {S : Type} `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable pool : object_heap Id.
  Local Notation store γ η := (CountedTransition.counted γ pool η).

  Lemma split_items γ (xs : list Id) :
    ([∗ mset] x ∈ (list_to_set_disj xs : gmultiset Id),root γ x) ⊣⊢
    ([∗ list] x ∈ xs,root γ x).
  Proof.
    induction xs as [|x xs IH].
    - by rewrite list_to_set_disj_nil big_sepMS_empty big_sepL_nil.
    - by rewrite list_to_set_disj_cons big_sepMS_disj_union big_sepMS_singleton IH big_sepL_cons.
  Qed.

  Lemma start s x :
    heap_closed pool -> rooted pool (occurrences x) ->
    ⊢ |==> ∃ γ η, group_facts γ (records pool) ∗
      resources (root γ) x ∗ store γ η s (occurrences x) None.
  Proof.
    iIntros (Hclosed Hlive).
    iMod (start_counted pool s _ Hclosed Hlive) as (γ η) "(Hfacts & _ & Hrs & Hw)".
    iModIntro. iExists γ,η. iFrame "Hfacts Hw".
    by iEval (rewrite /occurrences split_items slot_resources) in "Hrs".
  Qed.
End Bootstrap.
