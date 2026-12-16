From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects.
From SnakeEyes.Iris Require Import Contract Ownership OperatorPhase Realization
  GraphTransition CountedGraph.

Section Accounting.
  Context `{Countable Id}.
  Implicit Types (rs : gmultiset Id) (item : option Id).

  Definition without_root rs item :=
    match item with None => rs | Some x => rs ∖ {[+ x +]} end.

  Lemma remove_indicator rs item : without_root (with_indicator rs item) item = rs.
  Proof. destruct item; simpl; multiset_solver. Qed.

  Context `{!objectsG Σ Id}.
  Variable γ : object_names.
  Variable pool : object_heap Id.
  Local Notation owned := (accepted_ref (root γ)).

  Lemma take_exact rs item :
    available pool item -> object_store γ pool rs ==∗
      object_store γ pool (with_indicator rs item) ∗ owned item.
  Proof.
    destruct item as [x|].
    - iIntros (Hx) "Hs". by iApply (root_acquire with "Hs").
    - iIntros (_) "$". done.
  Qed.

  Lemma drop_exact rs item :
    object_store γ pool rs -∗ owned item ==∗ object_store γ pool (without_root rs item).
  Proof.
    destruct item as [x|].
    - iIntros "Hs Hx". by iApply (root_release with "Hs Hx").
    - by iIntros "$ _".
  Qed.

  Context {W A B : Type} `{!ghost_varG Σ (W * option Id)}.
  Variable η : gname.

  (* [rs] counts the caller's references and every outstanding
     temporary. The indicator occupies its own occurrence. *)
  Definition counted (w : W) rs (err : option Id) : iProp Σ :=
    (object_store γ pool (with_indicator rs err) ∗ ghost_var η 1 (w,err) ∗ owned err)%I.

  Lemma hide_roots w rs err : counted w rs err -∗ state γ pool η w err.
  Proof. iIntros "Hw". by iExists (with_indicator rs err). Qed.

  Lemma pending_live w rs err : counted w rs err -∗ ⌜available pool err⌝.
  Proof.
    destruct err; last by iIntros "_". iIntros "[Hs [_ He]]".
    by iApply (root_live with "Hs He").
  Qed.

  Variable action : A -> W -> option Id -> B * W * option Id.
  Variable consume : A -> option Id.
  Variable issue : B -> option Id.
  Definition transfer rs a b := with_indicator (without_root rs (consume a)) (issue b).

  Definition counted_step : binding Σ A B.
  Proof.
    refine {| run := λ a Φ, (∃ w rs err, let reply := action a w err in
      ⌜available pool reply.2⌝ ∗ ⌜available pool (issue reply.1.1)⌝ ∗
      counted w rs err ∗ owned (consume a) ∗
      (counted reply.1.2 (transfer rs a reply.1.1) reply.2 -∗
        owned (issue reply.1.1) -∗ Φ reply.1.1))%I |}.
    iIntros (a Φ Ψ) "H Hk".
    iDestruct "H" as (w rs err) "(%He & %Hx & Hw & Hin & Hout)".
    iExists w,rs,err. iFrame. do 2 (iSplit; first done).
    iIntros "Hw Hx". iApply "Hk". by iApply ("Hout" with "Hw Hx").
  Defined.

  Lemma run_counted a w rs err Φ :
    let reply := action a w err in
    available pool reply.2 -> available pool (issue reply.1.1) ->
    counted w rs err -∗ owned (consume a) -∗
    (counted reply.1.2 (transfer rs a reply.1.1) reply.2 -∗
      owned (issue reply.1.1) -∗ Φ reply.1.1) -∗ run counted_step a Φ.
  Proof. iIntros (reply He Hx) "Hw Hin Hout". iExists w,rs,err. by iFrame. Qed.

  (* Take the saved exception out of the ledger first, then transfer
     one argument / result occurrence and install the new indicator.
     These updates work also when all four objects are identical. *)
  Lemma realize_counted : realizable counted_step.
  Proof.
    iIntros (a Φ) "H". iDestruct "H" as (w rs err)
      "(%He & %Hx & [Hs [Hv Herr]] & Hin & Hout)".
    iMod (drop_exact _ _ with "Hs Herr") as "Hs".
    iEval (rewrite remove_indicator) in "Hs".
    iMod (drop_exact _ _ with "Hs Hin") as "Hs".
    iMod (take_exact _ _ Hx with "Hs") as "[Hs Hx]".
    iMod (take_exact _ _ He with "Hs") as "[Hs He]".
    iMod (ghost_var_update ((action a w err).1.2,(action a w err).2) with "Hv") as "Hv".
    iModIntro. iExists (action a w err).1.1.
    iApply ("Hout" with "[Hs Hv He] Hx"). by iFrame.
  Qed.
End Accounting.
