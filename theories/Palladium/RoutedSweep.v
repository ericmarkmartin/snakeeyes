From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Collection Tracing.
From SnakeEyes.Iris Require Import Ownership Collection Tracing.
From SnakeEyes.Palladium Require Import SavedGlobalModel SavedGlobalGraph.

Local Notation changed := (binding_heap EchoInstalled).

Lemma code_predecessor x d : object_at changed x d -> strong_edge d 6 -> x = 5.
Proof.
  intros Hx. destruct (decide (x = 5)) as [->|Hneq]; first done.
  enough (¬strong_edge d 6) by done. rewrite -children_exact.
  rewrite /object_at /binding_heap /binding_base in Hx.
  repeat (rewrite lookup_insert_Some in Hx; destruct Hx as [[He [= <-]]|[_ Hx]]).
  all: try (apply lookup_gset_to_gmap_Some in Hx as [_ [= <-]]).
  all: first [congruence|rewrite -bool_decide_eq_false; reflexivity].
Qed.

(* Once the getter rebinds the global, a registry cannot count on the
   original namespace entry to keep its replacement code alive. *)
Lemma routed_code_sweep rs :
  rooted changed rs ->
  (live (sweep changed rs) 6 <-> 6 ∈ rs ∨ 5 ∈ rs).
Proof.
  intros Hr. have Hpick := picker_sweep rs Hr.
  rewrite (sweep_live _ _ _ (binding_closed _) Hr) in Hpick.
  rewrite (sweep_live _ _ _ (binding_closed _) Hr).
  split.
  - intros H. inversion H as [|x d y Hreach Hx Hedge]; subst; first by left.
    right. apply code_predecessor in Hx; last done. subst x. by apply Hpick.
  - intros [H|H]; first by constructor.
    eapply ReachEdge with (x:=5) (d:=global_plain [6]); [by apply Hpick|done|].
    right. right. left. by constructor.
Qed.

Theorem routed_collect `{!objectsG Σ nat} γ rs :
  5 ∉ rs ->
  tracing_state γ changed rs -∗ root γ 6 ==∗
    tracing_state γ (sweep changed rs) rs ∗ retired_facts γ (candidates changed rs) ∗
    root γ 6 ∗ ⌜live (sweep changed rs) 6 ∧ ¬live (sweep changed rs) 5⌝.
Proof.
  iIntros (Habsent) "[Hs Hfacts] Hcode".
  iDestruct (trace_valid with "Hs") as %[_ Hr].
  iDestruct (root_present with "Hs Hcode") as %Hcode.
  iMod (trace_sweep with "[Hs Hfacts]") as "(Hs & Hdead & _)"; first by iFrame.
  iModIntro. iFrame. iPureIntro. rewrite (routed_code_sweep _ Hr) (picker_sweep _ Hr).
  by auto.
Qed.
