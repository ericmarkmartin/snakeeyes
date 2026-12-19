From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Errors ExceptionFields ArgumentSwap.
From SnakeEyes.Iris Require Import Contract Reference ExceptionFields LinkCleanup.

Section Sequence.
  Context {Σ : gFunctors} {H V : Type}.
  Variable get : binding Σ H V.
  Variable put : binding Σ (H * H) unit.
  Variable drop : binding Σ V unit.
  Variable valid : V -> Prop.

  Definition finish order p saved (Φ : V -> iProp Σ) : iProp Σ :=
    match order with
    | BeforeDrop => run get p (λ v, ⌜valid v⌝ ∗ run drop saved (λ _, Φ v))
    | AfterDrop => run drop saved (λ _, run get p (λ v, ⌜valid v⌝ ∗ Φ v))
    end%I.

  Definition calls order p q (Φ : V -> iProp Σ) : iProp Σ :=
    run get p (λ saved, ⌜valid saved⌝ ∗
      run put (p,q) (λ _, finish order p saved Φ))%I.
End Sequence.

Section Contracts.
  Context {Σ : gFunctors} {W O E H V : Type}.
  Variable m : field_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : H -> O -> iProp Σ.
  Variable live : H -> option O -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable release : O -> option E -> W -> W -> Prop.
  Local Notation ref := (optional_owned denotes owned).

  Variable valid : V -> Prop.
  Hypothesis Hvalid : ∀ v h, denotes v h -> valid v.

  (* Both loans survive all four calls. The held reference is consumed
     exactly once. When the answer is sampled early it must be framed
     across an arbitrary reentrant release. *)
  Theorem run_swap get put drop order p q x e value w err :
    instance_of (view m) w x = Some e ->
    readable m release order x e value w err ->
    getter_spec m runtime receiver ref Args get -∗
    set_args_spec m runtime receiver live put -∗
    release_spec runtime denotes owned release drop -∗
    receiver p x -∗ live q (Some value) -∗ runtime w err -∗
    calls get put drop valid order p q (λ v,
      receiver p x ∗ live q (Some value) ∗
      ∃ answer t, ⌜swap m release order e value w err answer t⌝ ∗
        ref (Some answer) v ∗ runtime t err)%I.
  Proof.
    iIntros (Hx Hread) "#Hget #Hput #Hdrop Hp Hq Hw".
    iApply (run_wand get with "(Hget [//] Hp Hw)").
    iIntros (s) "(Hp & Hs & Hw)".
    iSplit; first by iApply (typed owned denotes valid Hvalid with "Hs").
    iApply (run_wand put with "(Hput [//] Hp Hq Hw)").
    iIntros (_) "(Hp & Hq & H)". iDestruct "H" as (mid Hmid) "Hw".
    specialize (Hread mid Hmid).
    destruct order; simpl in Hread.
    - iApply (run_wand get with "(Hget [//] Hp Hw)").
      iIntros (v) "(Hp & Hv & Hw)".
      iSplit; first by iApply (typed owned denotes valid Hvalid with "Hv").
      iApply (run_wand drop with "(Hdrop Hs Hw)"). iIntros (_) "H".
      iDestruct "H" as (t Ht) "Hw". iFrame "Hp Hq".
      iExists (args m mid e), t. iFrame. iPureIntro. by exists mid.
    - iApply (run_wand drop with "(Hdrop Hs Hw)"). iIntros (_) "H".
      iDestruct "H" as (t Ht) "Hw". specialize (Hread t Ht).
      iApply (run_wand get with "(Hget [//] Hp Hw)").
      iIntros (v) "(Hp & Hv & Hw)".
      iSplit; first by iApply (typed owned denotes valid Hvalid with "Hv").
      iFrame "Hp Hq". iExists (args m t e), t. iFrame. iPureIntro. by exists mid.
  Qed.
End Contracts.
