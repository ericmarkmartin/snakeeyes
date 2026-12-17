From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace CompilerStages ExpressionRun.
From SnakeEyes.Iris Require Import Contract Loan ExpressionClient.
From SnakeEyes.CAPI Require Import Reference Binding ObjectCall AsciiConversion ExpressionRun.

Definition handles := ((loc * Qp) * (loc * Qp) * loc)%type.
Definition call (client : loc) (arg : handles) :=
  Call (Val client) [Val arg.1.1.1;Val arg.1.2.1;Val arg.2].

Section Client.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : profile W O E.
  Variable valid : W -> O * O -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable client : loc.

  Definition spec := ExpressionClient.spec model valid runtime name receiver
    (object_binding owned (call client)).

  (* Both directions preserve the complete postcondition of
     [wp_run_dispatch], including both string fractions. *)
  Theorem projection :
    (□ ∀ p q h a g w,⌜ready model valid a g w⌝ -∗
      name p a.1 -∗ name q a.2 -∗ receiver h g -∗ runtime w None -∗
      WP call client (p,q,h) {{ post model runtime receiver owned p q h a g w }})%I ⊣⊢ spec.
  Proof.
    iSplit.
    - iIntros "#Hclient !>" ([[p q] h] [a g] w Hv) "[[Hp Hq] Hg] Hw".
      iPoseProof ("Hclient" $! p q h a g w with "[//] Hp Hq Hg Hw") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (v) "(Hp & Hq & Hg & Hr)".
      iDestruct "Hr" as (out t Hstep) "Hr".
      iEval (rewrite -Iris.ObjectCall.result_reference_equiv) in "Hr". iDestruct "Hr" as "[Href Hw]".
      iExists out. iFrame "Href". iExists t. by iFrame.
    - iIntros "#Hclient !>" (p q h a g w Hv) "Hp Hq Hg Hw".
      iPoseProof ("Hclient" $! (p,q,h) (a,g) w with "[//] [Hp Hq Hg] Hw") as "Hcall";
        first by iFrame.
      iApply (wp_wand with "Hcall"). iIntros (v) "H".
      iDestruct "H" as (out) "[Href H]". iDestruct "H" as (t Hstep) "[[[Hp Hq] Hg] Hw]".
      rewrite /post /Iris.ExpressionRun.post. iFrame "Hp Hq Hg".
      iExists out,t. rewrite -Iris.ObjectCall.result_reference_equiv. by iFrame.
  Qed.

  Theorem wp_exact p q h a g w out t :
    ready model valid a g w -> effect_at (execute model a g) w out t ->
    spec -∗ name p a.1 -∗ name q a.2 -∗ receiver h g -∗ runtime w None -∗
    WP call client (p,q,h) {{ v,name p a.1 ∗ name q a.2 ∗ receiver h g ∗
      new_ref_result runtime owned out t v }}.
  Proof.
    iIntros (Hv Htrace) "Hapi Hp Hq Hg Hw".
    iPoseProof (ExpressionClient.run_exact model valid runtime name receiver
      (object_binding owned (call client)) (p,q,h) a g w out t Hv Htrace
      with "Hapi [Hp Hq Hg] Hw") as "Hcall"; first by iFrame.
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (r) "[Href [-> [[[Hp Hq] Hg] Hw]]]". iFrame "Hp Hq Hg".
    destruct out; by iFrame.
  Qed.
End Client.
