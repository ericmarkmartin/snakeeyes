From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result.
From SnakeEyes.Iris Require Import Contract Ownership GraphRead GraphHandles GraphIndicator
  GraphReplies GraphRoots Reference.

(* The base multiset includes all long-lived roots and outstanding
   temporaries, but excludes the pending exception. This separation
   makes a raised result and a scalar success share the same base. *)
Section Accounting.
  Context `{Countable Id}.
  Implicit Types (rs : gmultiset Id) (x : Id) (err : option Id).

  Definition with_indicator rs err :=
    match err with None => rs | Some x => rs ⊎ {[+ x +]} end.
  Definition with_return {A} (object : A -> option Id) rs (out : api_result A Id) :=
    match out with Returned a => with_indicator rs (object a) | Raised _ => rs end.

  Lemma indicator_drop rs x err :
    with_indicator (rs ⊎ {[+ x +]}) err ∖ {[+ x +]} = with_indicator rs err.
  Proof. destruct err; simpl; multiset_solver. Qed.

  Lemma return_swap {A} (object : A -> option Id) rs x (out : api_result A Id) :
    with_return object (rs ⊎ {[+ x +]}) out = with_return object rs out ⊎ {[+ x +]}.
  Proof. destruct out as [a|e]; last done. simpl. destruct (object a); simpl; multiset_solver. Qed.

  Lemma scalar_return {A} rs (out : api_result A Id) :
    with_return (λ _, None) rs out = rs.
  Proof. by destruct out. Qed.

  Context `{!objectsG Σ Id, !ghost_varG Σ (option Id)} {W : Type}.
  Variable γ : object_names.
  Variable ρ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> iProp Σ.

  Definition counted_state (w : W) rs err :=
    (object_store γ (heap w) (with_indicator rs err) ∗ error_slot γ ρ err ∗ extra w)%I.

  Lemma hide_count w rs err :
    counted_state w rs err -∗ indicator_runtime γ ρ heap extra w err.
  Proof. iIntros "(Hs & [Hv He] & Hx)". iFrame "Hv Hx". iExists _. by iFrame. Qed.

  Lemma counted_read {A B} (project : object_heap Id -> A -> option B) w rs err a b
      (Φ : B -> iProp Σ) :
    project (heap w) a = Some b -> counted_state w rs err -∗
    (counted_state w rs err -∗ Φ b) -∗ run (graph_read γ project) a Φ.
  Proof.
    iIntros (Hp) "[Hs Hrest] Hk". iApply (run_graph_read γ project (heap w) _ a b Φ Hp with "Hs").
    iIntros "Hs". iApply "Hk". by iFrame.
  Qed.

  Lemma counted_drop w rs err x (Φ : unit -> iProp Σ) :
    root γ x -∗ counted_state w (rs ⊎ {[+ x +]}) err -∗
    (counted_state w rs err -∗ Φ tt) -∗ run (graph_drop γ) (Some x) Φ.
  Proof.
    iIntros "Hx [Hs Hrest] Hk". iApply (run_drop with "Hs Hx"). iIntros "Hs".
    iEval (rewrite indicator_drop) in "Hs". iApply "Hk". by iFrame.
  Qed.

  Lemma counted_reply {A} (object : A -> option Id) w rs out :
    (∀ x, reply_target object out = Some x -> live (heap w) x) ->
    counted_state w rs None -∗ run (graph_reply γ ρ object) out (λ r,
      ⌜r = out⌝ ∗ reply_root γ object r ∗
        counted_state w (with_return object rs r) (pending_error r))%I.
  Proof.
    iIntros (Hlive) "(Hs & He & Hx)". destruct out as [a|e].
    - rewrite /= /reply_root /with_return /=. destruct (object a) as [x|] eqn:Ho.
      + iExists (heap w), rs. iFrame "Hs". iSplit; first by iPureIntro; apply (Hlive x Ho).
        iIntros "Hs Hr".
        iSplit; first done. iSplitL "Hr"; first iExact "Hr". by iFrame.
      + by iFrame.
    - iApply (run_install γ ρ (heap w) rs e _ (Hlive _ eq_refl) with "Hs He").
      iIntros "Hs He". by iFrame.
  Qed.
End Accounting.
