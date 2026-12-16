From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Length Condition.
From SnakeEyes.Iris Require Import Contract Construction Realization.

Section Guard.
  Context {Σ : gFunctors} {W H O E : Type} {m : Z}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable loan : H -> O -> iProp Σ.
  Variable test : O -> effect W bool E.
  Variable size : O -> effect W (length_value m) E.
  Variable ask : binding Σ H (api_result bool E).
  Variable count : binding Σ H (api_result (length_value m) E).

  Definition guard : binding Σ H (api_result Z E).
  Proof.
    refine {| run := λ p Φ, run ask p (λ r,
      match r with
      | Returned true => run count p (λ n, Φ (integer n))
      | Returned false => Φ (Returned 0%Z)
      | Raised e => Φ (Raised e)
      end) |}.
    iIntros (p Φ Ψ) "H Hk". iApply (run_wand ask with "H").
    iIntros ([[|]|e]) "H"; [|by iApply "Hk"|by iApply "Hk"].
    iApply (run_wand count with "H"). iIntros (n) "H". by iApply "Hk".
  Defined.

  Lemma realize_guard :
    realizable ask -> realizable count -> realizable guard.
  Proof.
    iIntros (Htest Hsize p Φ) "H".
    iMod (Htest p _ with "H") as ([[|]|e]) "H".
    - iMod (Hsize p _ with "H") as (n) "H". by iExists (integer n).
    - by iExists (Returned 0%Z).
    - by iExists (Raised e).
  Qed.

  (* The second service sees the receiver and state returned by the
     first service. Either callback can change the result of lookup. *)
  Lemma guard_spec :
    unary_spec runtime loan test ask -∗ unary_spec runtime loan size count -∗
    unary_spec runtime loan (guarded test size) guard.
  Proof.
    iIntros "#Htest #Hsize !>" (p x w) "Hp Hw".
    iApply (run_wand ask with "(Htest Hp Hw)"). iIntros (r) "H".
    iDestruct "H" as (mid Htest) "[Hp Hw]". destruct r as [[|]|e].
    - iApply (run_wand count with "(Hsize Hp Hw)"). iIntros (n) "H".
      iDestruct "H" as (after Hsize) "[Hp Hw]".
      iExists after. iFrame "Hp". iSplit; last by destruct n.
      iPureIntro. apply guarded_exact. exists (Returned true),mid. split; first done.
      by exists n.
    - iExists mid. iFrame. iPureIntro. by exists (Returned false),mid.
    - iExists mid. iFrame. iPureIntro. by exists (Raised e),mid.
  Qed.
End Guard.

Section Operands.
  Context {Σ : gFunctors} {W H O V E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable loan : H -> O -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable incoming : H -> O -> iProp Σ.
  Variable absent : V.
  Variable test : O -> effect W bool E.
  Variable ask : binding Σ H (api_result bool E).
  Variable promote : binding Σ H V.
  Variable second_on_true : bool.

  (* A caller lends one handle at a time, first for the test, then
     for promotion. This works even if both operands share a single
     linear permission. In all cases the complete frame returns. *)
  Definition lends (frame : iProp Σ) p x :=
    frame ⊢ loan p x ∗ (loan p x -∗ frame).

  Lemma same p x : lends (loan p x) p x.
  Proof. iIntros "$". by iIntros "H". Qed.

  Lemma left p x q y : lends (loan p x ∗ loan q y) p x.
  Proof. iIntros "[$ Hq] Hp". by iFrame. Qed.

  Lemma right p x q y : lends (loan p x ∗ loan q y) q y.
  Proof. iIntros "[Hp $] Hq". by iFrame. Qed.

  Lemma selected frame p x q y b :
    lends frame p x -> lends frame q y ->
    lends frame (pick second_on_true p q b) (pick second_on_true x y b).
  Proof. unfold pick. by destruct (Bool.eqb _ _). Qed.

  Definition select : binding Σ (H * H) V.
  Proof.
    refine {| run := λ a Φ, run ask a.1 (λ r,
      match r with
      | Returned b => run promote (pick second_on_true a.1 a.2 b) Φ
      | Raised _ => Φ absent
      end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand ask with "H").
    iIntros ([b|e]) "H"; last by iApply "Hk". by iApply (run_wand with "H Hk").
  Defined.

  Lemma realize_select :
    realizable ask -> realizable promote -> realizable select.
  Proof.
    iIntros (Hask Hpromote a Φ) "H". iMod (Hask a.1 _ with "H") as ([b|e]) "H".
    - by iApply (Hpromote _).
    - by iExists absent.
  Qed.

  Definition retained p q x y (r : api_result bool E) v : iProp Σ :=
    match r with
    | Returned b => (⌜denotes v (Some (pick second_on_true p q b))⌝ ∗
        incoming (pick second_on_true p q b) (pick second_on_true x y b))%I
    | Raised _ => ⌜v = absent⌝%I
    end.

  Definition post (frame : iProp Σ) p q x y w v : iProp Σ :=
    (∃ r last, ⌜test x w r last⌝ ∗ retained p q x y r v ∗
      frame ∗ runtime last (pending r))%I.

  Lemma select_spec frame p q x y w :
    lends frame p x -> lends frame q y ->
    unary_spec runtime loan test ask -∗
    retain_item_spec runtime denotes loan incoming promote -∗
    frame -∗ runtime w None -∗ run select (p,q) (post frame p q x y w).
  Proof.
    iIntros (Hl Hr) "#Htest #Hpromote Hframe Hw".
    iDestruct (Hl with "Hframe") as "[Hp Hput]".
    iApply (run_wand ask with "(Htest Hp Hw)"). iIntros (r) "H".
    iDestruct "H" as (last Htest) "[Hp Hw]". iDestruct ("Hput" with "Hp") as "Hframe".
    destruct r as [b|e].
    - iDestruct (selected frame p x q y b Hl Hr with "Hframe") as "[Hp Hput]".
      iApply (run_wand promote with "(Hpromote Hp Hw)"). iIntros (v) "(%Hv & Hp & Hin & Hw)".
      iExists (Returned b),last. iFrame "Hw". iSplit; first done.
      iSplitR "Hput Hp"; first by iFrame. by iApply "Hput".
    - iExists (Raised e),last. by iFrame.
  Qed.

  Lemma select_known frame p q x y w r last :
    lends frame p x -> lends frame q y -> effect_at (test x) w r last ->
    unary_spec runtime loan test ask -∗
    retain_item_spec runtime denotes loan incoming promote -∗
    frame -∗ runtime w None -∗
    run select (p,q) (λ v, retained p q x y r v ∗ frame ∗ runtime last (pending r))%I.
  Proof.
    iIntros (Hl Hr Hstep) "Htest Hcopy Hframe Hw".
    iPoseProof (select_spec frame p q x y w Hl Hr with "Htest Hcopy Hframe Hw") as "H".
    iApply (run_wand select with "H"). iIntros (v) "H".
    iDestruct "H" as (out after Hrun) "H".
    destruct (proj1 (Hstep _ _) Hrun) as [-> ->]. done.
  Qed.
End Operands.
