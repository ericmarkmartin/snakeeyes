From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing ExtendedStages CacheProgram.
From SnakeEyes.Iris Require Import Ownership Collection ArgumentList RootList
  LoanFrame CountedTransition RegisteredStart RegisteredReply ExtendedInputs.

(* One caller-owned protection for each element of [loans]. Actual
   argument slots may repeat an element. A slot establishes membership,
   while the list itself retains the linear occurrences. *)
Section Covers.
  Context `{Countable Id}.
  Definition distinct (x : request Id) := remove_dups (slots x).
  Definition occurrences (loans : list Id) : gmultiset Id := list_to_set_disj loans.

  Lemma protects x : covers (distinct x) (slots x).
  Proof. intros y Hy. by apply elem_of_remove_dups. Qed.

  Lemma minimal x loans :
    covers loans (slots x) -> covers loans (distinct x).
  Proof. intros Hc y Hy. apply Hc. by rewrite /distinct elem_of_remove_dups in Hy. Qed.

  Lemma same_support x y :
    y ∈ occurrences (distinct x) ↔ y ∈ ExtendedInputs.occurrences x.
  Proof.
    rewrite /occurrences /ExtendedInputs.occurrences !elem_of_list_to_set_disj.
    apply elem_of_remove_dups.
  Qed.

  Lemma same_liveness pool x :
    rooted pool (occurrences (distinct x)) ↔ rooted pool (ExtendedInputs.occurrences x).
  Proof. split; intros Hroot y Hy; apply Hroot; by apply same_support. Qed.

  Section Permissions.
    Context {Σ : gFunctors}.
    Variable loans : list Id.
    Definition member x : iProp Σ := ⌜x ∈ loans⌝%I.

    Lemma coverage x : resources member x ⊣⊢ ⌜covers loans (slots x)⌝.
    Proof.
      rewrite -slot_resources /member big_sepL_pure. apply bi.pure_proper.
      split.
      - intros Hlookup a Ha. destruct (list_elem_of_lookup_1 _ _ Ha) as [i Hi].
        by apply (Hlookup i).
      - intros Hc i a Hi. apply Hc. by eapply list_elem_of_lookup_2.
    Qed.
  End Permissions.

  Context {S : Type} `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable pool : object_heap Id.
  Variable η : gname.
  Variable loans : list Id.

  Definition protected : world S Id -> option Id -> iProp Σ :=
    reserved (list_roots γ loans) (registered γ pool η).

  Theorem live_slots x s rs err :
    resources (member loans) x -∗ protected (s,rs) err -∗
    ⌜Forall (live pool) (slots x)⌝.
  Proof.
    rewrite coverage. iIntros (Hc) "[Hroots [Hs _]]".
    iDestruct (list_roots_live with "Hs Hroots") as %Hlive.
    iPureIntro. apply Forall_forall. intros y Hy.
    apply (proj1 (Forall_forall _ _) Hlive). by apply Hc.
  Qed.

  Theorem initialized s :
    heap_closed pool -> rooted pool (occurrences loans) ->
    ⊢ |==> ∃ γ η,group_facts γ (records pool) ∗
      list_roots γ loans ∗ CountedTransition.counted γ pool η s (occurrences loans) None.
  Proof.
    iIntros (Hclosed Hlive).
    iMod (start_counted pool s (occurrences loans) Hclosed Hlive)
      as (g key) "(Hfacts & _ & Hroots & Hw)".
    iModIntro. iExists g,key. iFrame "Hfacts Hw".
    iEval (rewrite /occurrences split_items) in "Hroots". done.
  Qed.
End Covers.
