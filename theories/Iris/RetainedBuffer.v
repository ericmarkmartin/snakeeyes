From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text StringBuffers.
From SnakeEyes.Iris Require Import Contract Effects Reference ObjectCall StringBuffers Realization.

(* A reader can take a fraction from the interpreter, e.g. to inspect
   one byte before resuming it. To issue a second runtime call, the
   returned buffer must instead stay available through a separate live
   handle. This extra guarantee has to come from the implementation. *)
Section Trade.
  Context {Σ : gFunctors} {W O B E H V : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owns : H -> O -> iProp Σ.
  Variable view : O -> effect W (B * text) E.
  Variable loan : B -> text -> V -> iProp Σ -> iProp Σ.

  Definition trade : iProp Σ :=
    (□ ∀ x w k data mid v h, ⌜view x w (Returned (k,data)) mid⌝ -∗ owns h x -∗
      loan k data v (runtime mid None) -∗ runtime mid None ∗ loan k data v (owns h x))%I.

  Variable handle : V -> B -> Prop.
  Definition close : iProp Σ :=
    (□ ∀ k data v R, loan k data v R -∗ ⌜handle v k⌝ ∗ R)%I.
  Definition reopen : iProp Σ :=
    (□ ∀ x w k data mid v h, ⌜view x w (Returned (k,data)) mid⌝ -∗ ⌜handle v k⌝ -∗
      owns h x -∗ runtime mid None -∗ runtime mid None ∗ loan k data v (owns h x))%I.

  Lemma trade_by_reopen : close -∗ reopen -∗ trade.
  Proof.
    iIntros "#Hclose #Hopen !>" (x w k data mid v h Hview) "Hh Hloan".
    iDestruct ("Hclose" with "Hloan") as "[%Hv Hw]".
    by iApply ("Hopen" $! x w k data mid v h with "[//] [//] Hh Hw").
  Qed.
End Trade.

Section Entry.
  Context {Σ : gFunctors} {H B V P : Type}.
  Variable describes : V -> option B -> Prop.
  Variable test : B -> iProp Σ.
  Variable missing : V.
  Variable fetch : binding Σ H V.
  Variable consume : binding Σ (B * P) V.

  Definition inspect (Φ : V -> iProp Σ) v : iProp Σ :=
    ((⌜describes v None⌝ ∗ Φ missing) ∨
      ∃ k q, ⌜describes v (Some k)⌝ ∗ test k ∗ run consume (k,q) Φ)%I.

  Definition use_buffer : binding Σ H V.
  Proof.
    refine {| run := λ h Φ, run fetch h (inspect Φ) |}.
    iIntros (h Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros (v) "[[Hnone H]|H]".
    - iLeft. iFrame. by iApply "Hk".
    - iRight. iDestruct "H" as (k q) "(Hsome & Htest & H)".
      iExists k,q. iFrame. by iApply (run_wand with "H Hk").
  Defined.

  Lemma realize_use_buffer :
    realizable fetch -> realizable consume -> realizable use_buffer.
  Proof.
    iIntros (Hfetch Hconsume h Φ) "H".
    iMod (Hfetch h _ with "H") as (v) "[[_ H]|H]"; first by iExists missing.
    iDestruct "H" as (k q) "(_ & _ & H)". by iApply (Hconsume (k,q)).
  Qed.
End Entry.

Section Retained.
  Context {Σ : gFunctors} {W O B E H V P : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owns : H -> O -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable missing : V.
  Variable view : O -> effect W (B * text) E.
  Variable loan : B -> text -> V -> iProp Σ -> iProp Σ.
  Variable describes : V -> option B -> Prop.
  Variable test : B -> iProp Σ.
  Variable name : B * P -> text -> iProp Σ.
  Variable prefix : text -> text.
  Variable action : text -> effect W O E.

  Definition view_spec (entry : binding Σ H V) : iProp Σ :=
    (□ ∀ h x w, owns h x -∗ runtime w None -∗ run entry h (λ v,
      owns h x ∗ ∃ out mid, ⌜view x w out mid⌝ ∗
        borrowed runtime loan (λ v, describes v None) out mid v))%I.

  Definition expose : iProp Σ :=
    (□ ∀ k data v R, loan k data v R -∗ ⌜describes v (Some k)⌝ ∗ test k ∗
      ∃ q, name (k,q) (prefix data) ∗ (name (k,q) (prefix data) -∗ R))%I.

  Lemma implement_use fetch consume :
    denotes missing None ->
    view_spec fetch -∗ trade runtime owns view loan -∗ expose -∗
    unary_spec runtime name action (owned_binding denotes owns consume) -∗
    unary_spec runtime owns (λ x, chain (view x) (λ r, action (prefix r.2)))
      (owned_binding denotes owns (use_buffer describes test missing fetch consume)).
  Proof.
    intros Hmissing. iIntros "#Hview #Htrade #Hexpose #Hconsume !>" (h x w) "Hx Hw".
    iApply (run_wand fetch with "(Hview Hx Hw)"). iIntros (v) "[Hx H]".
    iDestruct "H" as ([[k data]|e] mid Hstep) "H".
    - iDestruct ("Htrade" $! x w k data mid v h with "[//] Hx H") as "[Hw Hloan]".
      iDestruct ("Hexpose" with "Hloan") as "(%Hok & Htest & H)".
      iDestruct "H" as (q) "[Hname Hclose]".
      iRight. iExists k,q. iFrame "Htest". iSplit; first done.
      iApply (run_wand consume with "(Hconsume Hname Hw)"). iIntros (z) "H".
      iDestruct "H" as (out) "[Href H]". iDestruct "H" as (after Hread) "[Hname Hw]".
      iExists out. iFrame "Href". iExists after. iFrame "Hw".
      iSplit; last by iApply "Hclose". iPureIntro. by exists (Returned (k,data)),mid.
    - iDestruct "H" as "[%Habsent Hw]". iLeft. iSplit; first done.
      iExists (Raised e). iSplit; first done. iExists mid. iFrame.
      iPureIntro. by exists (Raised e),mid.
  Qed.
End Retained.
