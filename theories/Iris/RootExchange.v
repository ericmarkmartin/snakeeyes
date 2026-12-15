From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectProgram.
From SnakeEyes.Iris Require Import Contract Effects Methods Ownership OperatorPhase
  GraphTransition Realization.

(* Multiple occurrences of the same identity contribute separate roots.
   The pool keeps the underlying objects live while the graph fragments
   move between the cursor, the caller and the world. *)
Section Exchange.
  Context `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable pool : object_heap Id.
  Local Notation hold := (root γ).
  Hypothesis Hlive : ∀ x, live pool x.

  Definition roots (xs : list Id) : iProp Σ := ([∗ list] x ∈ xs, hold x)%I.

  Lemma join xs ys : roots (xs ++ ys) ⊣⊢ roots xs ∗ roots ys.
  Proof. apply big_sepL_app. Qed.

  Lemma one x : roots [x] ⊣⊢ hold x.
  Proof. apply big_sepL_singleton. Qed.

  Lemma none : roots [] ⊣⊢ emp.
  Proof. apply big_sepL_nil. Qed.

  Lemma more x xs : roots (x :: xs) ⊣⊢ hold x ∗ roots xs.
  Proof. apply big_sepL_cons. Qed.

  Lemma take_many rs xs :
    object_store γ pool rs ==∗ ∃ next, object_store γ pool next ∗ roots xs.
  Proof.
    revert rs. induction xs as [|x xs IH]; iIntros (rs) "H".
    - iModIntro. iExists rs. rewrite none. by iFrame.
    - iMod (root_acquire _ _ _ x (Hlive x) with "H") as "[H Hx]".
      iMod (IH with "H") as (next) "[H Hxs]".
      iModIntro. iExists next. rewrite more. by iFrame.
  Qed.

  Lemma retire_many rs xs :
    object_store γ pool rs -∗ roots xs ==∗ ∃ next, object_store γ pool next.
  Proof.
    revert rs. induction xs as [|x xs IH]; iIntros (rs) "H Hxs".
    - iModIntro. by iExists rs.
    - iEval (rewrite more) in "Hxs". iDestruct "Hxs" as "[Hx Hxs]".
      iMod (root_release _ _ _ x with "H Hx") as "H".
      by iApply (IH with "H Hxs").
  Qed.

  Context {W A B : Type} `{!ghost_varG Σ (W * option Id)}.
  Variable η : gname.
  Variable kept : W -> list Id.
  Local Notation world := (state (W:=W) γ pool η).

  Definition account w err : iProp Σ := (world w err ∗ roots (kept w))%I.

  Variable action : A -> W -> option Id -> B * W * option Id.
  Variable consume : A -> list Id.
  Variable issue : B -> list Id.

  Definition exchange : binding Σ A B.
  Proof.
    refine {| run := λ a Φ, (∃ w err, let r := action a w err in
      account w err ∗ roots (consume a) ∗
      (account r.1.2 r.2 -∗ roots (issue r.1.1) -∗ Φ r.1.1))%I |}.
    iIntros (a Φ Ψ) "H Hk". iDestruct "H" as (w err) "(Hw & Hin & Hout)".
    iExists w,err. iFrame. iIntros "Hw Hx". iApply "Hk". by iApply ("Hout" with "Hw Hx").
  Defined.

  Lemma run_exchange a w err Φ :
    let response := action a w err in
    account w err -∗ roots (consume a) -∗
    (account response.1.2 response.2 -∗ roots (issue response.1.1) -∗ Φ response.1.1) -∗
    run exchange a Φ.
  Proof. iIntros (r) "Hw Hin Hout". iExists w,err. by iFrame. Qed.

  Lemma realize_exchange : realizable exchange.
  Proof.
    iIntros (a Φ) "H". iDestruct "H" as (w err) "([Hw Hkept] & Hin & Hout)".
    set r := action a w err.
    have Herror : available pool r.2 by destruct r.2; [apply Hlive|done].
    iDestruct "Hw" as (rs) "(Hs & Hv & Herr)".
    iMod (retire_many _ _ with "Hs Hin") as (ri) "Hs".
    iMod (retire_many _ _ with "Hs Hkept") as (rk) "Hs".
    iMod (drop_root _ _ with "Hs Herr") as (ro) "Hs".
    iMod (take_root γ pool _ _ Herror with "Hs") as (re) "[Hs He]".
    iMod (take_many _ (kept r.1.2) with "Hs") as (rw) "[Hs Hkept]".
    iMod (take_many _ (issue r.1.1) with "Hs") as (rx) "[Hs Hx]".
    iMod (ghost_var_update (r.1.2,r.2) with "Hv") as "Hv".
    iModIntro. iExists r.1.1. iApply ("Hout" with "[Hs Hv He Hkept] Hx").
    iFrame "Hkept". iExists rx. by iFrame.
  Qed.
End Exchange.

Section Program.
  Context `{Countable Id, !objectsG Σ Id} {W A B : Type} `{!ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable pool : object_heap Id.
  Variable η : gname.
  Variable kept : W -> list Id.
  Variable f : A -> program W B Id.
  Variable consume : A -> list Id.
  Variable issue : B -> list Id.
  Local Notation runtime := (account γ pool η kept).
  Local Notation owned xs := (roots γ xs).

  Definition call := exchange γ pool η kept
    (λ a w _, ((f a w).1,(f a w).2,pending (f a w).1)) consume
    (λ out, match out with Returned b => issue b | Raised _ => [] end).

  Lemma realize_call : (∀ x, live pool x) -> realizable call.
  Proof. intros Hlive. apply realize_exchange. done. Qed.

  Lemma run_call a w :
    runtime w None -∗ owned (consume a) -∗
    run_effect runtime call a (related (f a)) w
      (λ out _, success_refs (λ b, owned (issue b)) out).
  Proof.
    iIntros "Hw Hin". iExists w,None. iFrame. iIntros "Hw Hout".
    iExists (f a w).2. iFrame "Hw". iSplit; first done.
    by destruct (f a w) as [[x|e] after].
  Qed.
End Program.
