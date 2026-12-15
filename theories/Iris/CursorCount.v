From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import DictWalk.
From SnakeEyes.Iris Require Import Contract Realization DictWalk CursorState BoundedLoop.

Section Count.
  Context {H : Type} {Σ : gFunctors}.
  Local Notation slot := (option gname).
  Local Notation args := (H * slot * nat)%type.
  Variable next : binding Σ (H * slot * slot * slot) bool.

  Definition advance : binding Σ args (args + nat).
  Proof.
    refine {| run := λ a Φ, run next (a.1.1,a.1.2,None,None)
      (λ b, Φ (if b then inl (a.1,S a.2) else inr a.2)) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand next with "H").
    iIntros (b) "H". by iApply "Hk".
  Defined.

  (* The fallback branch is unreachable for any sufficient physical bound. *)
  Definition stop : binding Σ args nat.
  Proof.
    refine {| run := λ a Φ, Φ a.2 |}. iIntros (a Φ Ψ) "H Hk". by iApply "Hk".
  Defined.
  Definition count := unroll advance stop.

  Lemma realize_count n : realizable next -> realizable (count n).
  Proof.
    intros Hnext. apply realize_unroll.
    - iIntros ([[p pos] total] Φ) "H".
      iMod (Hnext (p,pos,None,None) _ with "H") as (b) "H". by iExists _.
    - iIntros (a Φ) "H". by iExists a.2.
  Qed.

  Context {W E O : Type} `{!ghost_varG Σ (cursor_cell O)}.
  Variable model : walk_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable limit : Z.
  Local Notation num := (number (O:=O)).
  Local Notation spec := (walk_spec model runtime receiver limit num (output live) next).
  Variables (x : O) (w : W) (err : option E) (xs : cells O).
  Hypothesis physical : positions model w x = Some xs.
  Hypothesis fits : (Z.of_nat (length xs) <= limit)%Z.

  Definition before (a : args) i : iProp Σ :=
    (⌜(0 <= i)%Z⌝ ∗ receiver a.1.1 x ∗ runtime w err ∗ num a.1.2 i)%I.
  Definition rank (_ : args) i := length (remaining xs i).
  Definition after (a : args) i (n : nat) : iProp Σ :=
    (⌜n = (a.2 + rank a i)%nat⌝ ∗ receiver a.1.1 x ∗ runtime w err ∗
      ∃ j, ⌜dict_next xs j = None⌝ ∗ num a.1.2 j)%I.

  Lemma advance_correct :
    spec -∗ step_rule advance before after (decreases rank).
  Proof.
    iIntros "#Hnext !>" ([[p pos] n] i) "(%Hi & Hp & Hw & Hi)".
    iPoseProof ("Hnext" $! p pos None None None None x w err xs i
      with "[//] [//] Hp Hw Hi [//] [//]") as "H".
    iApply (run_wand next with "H"). iIntros (b) "(Hp & Hw & H)".
    have Hstep := next_progress xs i Hi.
    destruct (dict_next xs i) as [[j [k v]]|] eqn:Hnext.
    - destruct Hstep as [[Hj _] Htail].
      iDestruct "H" as "(-> & Hj & _)". iExists j. iSplit.
      { iPureIntro. rewrite /decreases /rank Htail /=. lia. }
      iSplitL "Hp Hw Hj".
      { rewrite /before /=. iFrame. iPureIntro. lia. }
      iIntros (r) "(%Hn & Hp & Hw & Hfinal)". rewrite /after. iFrame.
      iPureIntro. rewrite /rank /= in Hn *. rewrite Htail /=. lia.
    - iDestruct "H" as "(-> & Hi & _)". rewrite /after. iFrame.
      iSplit; last done.
      iPureIntro. rewrite /rank /= Hstep /=. lia.
  Qed.

  Lemma run_count fuel p pos :
    (length xs < fuel)%nat -> spec -∗
    receiver p x -∗ runtime w err -∗ num pos 0 -∗
    run (count fuel) (p,pos,0%nat) (λ n,
      ⌜n = length (live_entries xs)⌝ ∗ receiver p x ∗ runtime w err ∗
      ∃ j, ⌜dict_next xs j = None⌝ ∗ num pos j)%I.
  Proof.
    iIntros (Hfuel) "#Hnext Hp Hw Hi".
    iPoseProof (advance_correct with "Hnext") as "#Hstep".
    iPoseProof (bounded_loop advance before after stop rank fuel
      with "Hstep") as "#H".
    iApply ("H" $! (p,pos,0%nat) 0%Z with "[] [Hp Hw Hi]").
    - iPureIntro. change (length (live_entries xs) < fuel)%nat. have := live_length xs. lia.
    - rewrite /before /=. by iFrame.
  Qed.
End Count.
