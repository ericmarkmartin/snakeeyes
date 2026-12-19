From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Exception Errors ExceptionFields LinkCleanup.
From SnakeEyes.Iris Require Import Contract Reference ExceptionFields.

Section Cleanup.
  Context {Σ : gFunctors} {W O E H V : Type}.
  Variable m : field_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : H -> O -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable release : O -> option E -> W -> W -> Prop.
  Local Notation ref := (optional_owned denotes owned).

  Variable valid : V -> Prop.
  Variable null : V.
  Hypothesis Hvalid : ∀ v h, denotes v h -> valid v.
  Hypothesis Hnull : denotes null None.

  Lemma typed v obj : ref obj v -∗ ⌜valid v⌝.
  Proof.
    destruct obj.
    - iDestruct 1 as (p Hp) "_". iPureIntro. by apply (Hvalid _ _ Hp).
    - iIntros "%Hv". iPureIntro. by apply (Hvalid _ _ Hv).
  Qed.

  (* The setter receives the null value, never the getter's result.
     The held reference is framed across the complete setter call. *)
  Theorem run_cleanup k get put drop p x e w err :
    instance_of (view m) w x = Some e ->
    getter_spec m runtime receiver ref (Link k) get -∗
    set_link_spec m runtime receiver ref k put -∗
    release_spec runtime denotes owned release drop -∗
    receiver p x -∗ runtime w err -∗
    run get p (λ v,⌜valid v⌝ ∗ run put (p,null) (λ _,run drop v (λ _,
      receiver p x ∗ ∃ t,⌜cleanup m release k e w err t⌝ ∗ runtime t err)))%I.
  Proof.
    iIntros (Hx) "#Hget #Hput #Hdrop Hp Hw".
    iApply (run_wand get with "(Hget [//] Hp Hw)").
    iIntros (v) "(Hp & Hv & Hw)". iSplit; first by iApply (typed with "Hv").
    iPoseProof ("Hput" $! p null x e None w err with "[//] Hp [] Hw") as "H".
    - done.
    - iApply (run_wand put with "H"). iIntros (_) "[Hp H]".
      iDestruct "H" as (mid Hclear) "Hw".
      iApply (run_wand drop with "(Hdrop Hv Hw)"). iIntros (_) "H".
      iDestruct "H" as (t Hdrop) "Hw". iFrame "Hp". iExists t. iFrame.
      iPureIntro. exists mid. split; first done.
      change (release_effect release (linked m k w e) err mid t) in Hdrop.
      by destruct (linked m k w e).
  Qed.
End Cleanup.
