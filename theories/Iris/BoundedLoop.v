From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Iris Require Import Contract Loop Realization.

Section Bounded.
  Context {Σ : gFunctors} {A R W : Type}.
  Variable step : binding Σ A (A + R).
  Variable pre : A -> W -> iProp Σ.
  Variable post : A -> W -> R -> iProp Σ.

  (* An optional side condition constrains recursive calls. Using True
     recovers guarded iteration. A decreasing rank permits finite
     unrolling and total realizability for logical implementations. *)
  Definition step_rule (decrease : A -> W -> A -> W -> Prop) : iProp Σ :=
    (□ ∀ a w, pre a w -∗ run step a (λ branch,
       match branch with
       | inl b => ∃ mid, ⌜decrease a w b mid⌝ ∗ pre b mid ∗
                       (∀ r, post b mid r -∗ post a w r)
       | inr r => post a w r
       end))%I.

  Lemma forget_rule decrease :
    step_rule decrease -∗ loop_step step pre post.
  Proof.
    iIntros "#Hstep !>" (a w) "Hpre". iApply (run_wand with "(Hstep Hpre)").
    iIntros ([b|r]) "H"; last done. iDestruct "H" as (mid _) "H". by iExists mid.
  Qed.

  Definition prepend (tail : binding Σ A R) : binding Σ A R.
  Proof.
    refine {| run := λ a Φ, run step a (λ branch, match branch with
    | inl b => run tail b Φ
    | inr r => Φ r
    end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand step with "H"). iIntros ([b|r]) "H".
    - by iApply (run_wand tail with "H Hk").
    - by iApply "Hk".
  Defined.

  Variable fallback : binding Σ A R.
  Fixpoint unroll (n : nat) : binding Σ A R :=
    match n with O => fallback | S k => prepend (unroll k) end.

  Variable rank : A -> W -> nat.
  Definition decreases a w b mid := (rank b mid < rank a w)%nat.

  (* Any fallback suffices. It is unreachable from the declared inputs. *)
  Lemma bounded_loop n :
    step_rule decreases -∗
    □ ∀ a w, ⌜(rank a w < n)%nat⌝ -∗ pre a w -∗ run (unroll n) a (post a w).
  Proof.
    induction n as [|n IH].
    - iIntros "_ !>" (a w Hn) "Hpre". lia.
    - iIntros "#Hstep". iPoseProof (IH with "Hstep") as "#IH".
      iIntros "!>" (a w Hn) "Hpre". iApply (run_wand step with "(Hstep Hpre)").
      iIntros ([b|r]) "H"; last done.
      iDestruct "H" as (mid Hlt) "[Hpre Hk]".
      iApply (run_wand (unroll n) with "(IH [] Hpre) Hk").
      iPureIntro. unfold decreases in Hlt. lia.
  Qed.

  Lemma realize_unroll n :
    realizable step -> realizable fallback -> realizable (unroll n).
  Proof.
    intros Hstep Hfallback. induction n as [|n IH]; first exact Hfallback.
    iIntros (a Φ) "H". iMod (Hstep a _ with "H") as ([b|r]) "H".
    - by iApply (IH b).
    - by iExists r.
  Qed.
End Bounded.
