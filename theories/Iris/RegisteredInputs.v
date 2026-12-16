From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing CacheProgram ModuleMetadata.
From SnakeEyes.Iris Require Import Ownership OperatorPhase GraphTransition ModuleMetadata.

Section Roots.
  Context `{Countable Id}.
  Variable pool : object_heap Id.
  Implicit Types rs : gmultiset Id.

  Lemma register_live rs x :
    rooted pool (register rs x) ↔ rooted pool rs ∧ available pool x.
  Proof.
    destruct x as [x|]; last (split; [by intros|by intros []]).
    split.
    - intros Hroots. split.
      + intros y Hy. apply Hroots. by apply gmultiset_elem_of_disj_union; left.
      + apply Hroots. apply gmultiset_elem_of_disj_union. right.
        by apply gmultiset_elem_of_singleton.
    - intros [Hroots Hlive] y Hy. apply gmultiset_elem_of_disj_union in Hy as [Hy|Hy].
      + by apply Hroots.
      + by apply gmultiset_elem_of_singleton in Hy as ->.
  Qed.

  Definition request_roots rs (a : request Id) :=
    register (register (rs ⊎ {[+ name a +]} ⊎ {[+ code a +]}) (source a)) (cached a).

  Lemma request_live rs a :
    rooted pool rs -> live pool (name a) -> live pool (code a) ->
    available pool (source a) -> available pool (cached a) -> rooted pool (request_roots rs a).
  Proof.
    intros Hr Hn Hco Hs Hc. rewrite /request_roots !register_live.
    split; last done. split; last done.
    intros y. rewrite !gmultiset_elem_of_disj_union !gmultiset_elem_of_singleton.
    intros [[Hy| ->]| ->]; [apply Hr| |];done.
  Qed.

  Context `{!objectsG Σ Id}.
  Variable γ : object_names.
  Local Notation hold := (root γ).
  Local Notation roots rs := ([∗ mset] x ∈ rs, hold x)%I.

  Lemma register_split rs x :
    roots (register rs x) ⊣⊢ roots rs ∗ accepted_ref hold x.
  Proof.
    destruct x as [x|]; last by rewrite /= bi.sep_emp.
    by rewrite /register big_sepMS_disj_union big_sepMS_singleton.
  Qed.

  Lemma request_split rs a :
    roots (request_roots rs a) ⊣⊢ roots rs ∗ input hold a.
  Proof.
    rewrite /request_roots !register_split !big_sepMS_disj_union !big_sepMS_singleton.
    iSplit.
    - iIntros "[[[[Hrs Hn] Hco] Hs] Hc]". by iFrame.
    - iIntros "[Hrs [[[Hn Hco] Hs] Hc]]". by iFrame.
  Qed.
End Roots.
