From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects RetryOnce.
From SnakeEyes.Iris Require Import Contract Indicator OptionalObject Realization.

(* A scalar conversion can return its error sentinel on success. Ignore
   the scalar, check the indicator, clear a failure and try once more.
   In particular, the second invocation starts after any finalizers
   run when the first exception is dropped. *)
Section Program.
  Context {Σ : gFunctors} {A V D E : Type}.
  Variable call : binding Σ A (api_result D E).
  Variable clear : binding Σ unit unit.
  Variable probe : binding Σ unit V.
  Variable test : V -> bool -> iProp Σ.

  Definition retry_probe : binding Σ A V.
  Proof.
    refine {| run := λ a Φ, run call a (λ _, run probe tt (λ flag,
      (test flag false ∗ run probe tt Φ) ∨
      (test flag true ∗ run clear tt (λ _, run call a (λ _, run probe tt Φ)))))%I |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (_) "H".
    iApply (run_wand with "H"). iIntros (flag) "[[Ht H]|[Ht H]]".
    - iLeft. iFrame "Ht". by iApply (run_wand with "H Hk").
    - iRight. iFrame "Ht". iApply (run_wand with "H"). iIntros (_) "H".
      iApply (run_wand with "H"). iIntros (_) "H". by iApply (run_wand with "H Hk").
  Defined.

  Lemma realize_retry_probe :
    realizable call -> realizable clear -> realizable probe -> realizable retry_probe.
  Proof.
    iIntros (Hcall Hclear Hprobe a Φ) "H".
    iMod (Hcall a _ with "H") as (_) "H". iMod (Hprobe tt _ with "H") as (flag) "H".
    iDestruct "H" as "[[_ H]|[_ H]]"; first by iApply Hprobe.
    iMod (Hclear tt _ with "H") as (_) "H". iMod (Hcall a _ with "H") as (_) "H".
    by iApply Hprobe.
  Qed.

  Context {W O H : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : A -> O -> iProp Σ.
  Variable exception_type : W -> E -> H.
  Variable denotes : V -> option H -> Prop.
  Variable action : O -> effect W D E.
  Variable dismiss : E -> W -> W -> Prop.

  Definition post q x w v : iProp Σ :=
    (receiver q x ∗ ∃ out after, ⌜retry_once (action x) dismiss w out after⌝ ∗
      ⌜observed exception_type denotes after (pending out) v⌝ ∗
      runtime after (pending out))%I.

  Lemma run_retry_probe q x w :
    unary_spec runtime receiver action call -∗
    indicator_spec runtime test probe -∗
    occurred_spec runtime exception_type denotes probe -∗
    clear_spec runtime dismiss clear -∗ receiver q x -∗ runtime w None -∗
    run retry_probe q (post q x w).
  Proof.
    iIntros "#Hcall #Htest #Hprobe #Hclear Hx Hw".
    iApply (run_unary with "Hcall Hx Hw"). iIntros (out mid Hfirst) "Hx Hw".
    iApply (run_wand with "(Htest Hw)"). iIntros (v) "[Ht Hw]". destruct out as [y|e].
    - iLeft. iFrame "Ht". iApply (run_wand with "(Hprobe Hw)"). iIntros (r) "[%Hr Hw]".
      iFrame "Hx". iExists (Returned y),mid. iFrame "Hw". iSplit; last done.
      iPureIntro. left. by exists y.
    - iRight. iFrame "Ht". iApply (run_wand with "(Hclear Hw)"). iIntros (_) "H".
      iDestruct "H" as (fresh Hclear) "Hw".
      iApply (run_unary with "Hcall Hx Hw"). iIntros (out after Hsecond) "Hx Hw".
      iApply (run_wand with "(Hprobe Hw)"). iIntros (r) "[%Hr Hw]".
      iFrame "Hx". iExists out,after. iFrame "Hw". iSplit; last done.
      iPureIntro. right. exists fresh. split; last done. by exists e,mid.
  Qed.
End Program.
