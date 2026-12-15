From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects TemporaryKey KeyedTemporary.
From SnakeEyes.Iris Require Import Contract Effects Reference ObjectCall Temporary Keyed.

Section Keyed.
  Context {Σ : gFunctors} {W O E I K P Q H V : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable argument : P -> I -> iProp Σ.
  Variable receiver owns : H -> O -> iProp Σ.
  Variable key : Q -> K -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable test : H -> iProp Σ.
  Variable valid : W -> I -> K -> Prop.
  Variable allowed : W -> O -> K -> Prop.
  Variable first : I -> K -> effect W O E.
  Variable next : O -> K -> effect W O E.
  Variable release : O -> option E -> W -> W -> Prop.

  Definition keyed_post p q input k w r :=
    (argument p input ∗ key q k ∗ owned_post runtime denotes owns
      (keyed_temporary first next release input k w) r)%I.

  (* The key can own storage. The first call returns that resource for
     the second to borrow, including when the key is a C string. *)
  Lemma run_keyed_temporary make use drop p q input k w :
    valid w input k -> ready allowed (λ x, first x k) input k w ->
    keyed_spec runtime argument key valid first (owned_binding denotes owns make) -∗
    keyed_spec runtime receiver key allowed next (owned_binding denotes owns use) -∗
    release_spec runtime denotes owns release drop -∗ object_loan receiver owns test -∗
    argument p input -∗ key q k -∗ runtime w None -∗
    run make (p,q) (λ v,
      (⌜denotes v None⌝ ∗ ∀ z, ⌜denotes z None⌝ -∗ keyed_post p q input k w z) ∨
      (∃ h, ⌜denotes v (Some h)⌝ ∗ test h ∗
        run use (h,q) (λ r, ⌜∃ value, denotes r value⌝ ∗
          run drop v (λ _, keyed_post p q input k w r))))%I.
  Proof.
    iIntros (Hvalid Hready) "#Hmake #Huse Hdrop Hloan Hp Hq Hw".
    iPoseProof ("Hmake" $! p q input k w with "[//] Hp Hq Hw") as "H".
    iApply (run_temporary runtime receiver owns denotes test release make use drop
      (λ h, (h,q)) (p,q) w (argument p input ∗ key q k)%I
      (first input k) (λ x, next x k) (keyed_post p q input k w)
      with "H Hdrop Hloan [] []").
    - iIntros (h x mid Hfirst) "Hx [Hp Hq] Hw".
      iPoseProof ("Huse" $! h q x k mid with "[] Hx Hq Hw") as "H";
        first by iPureIntro; apply Hready.
      iApply (run_effect_wand with "H [Hp]"). iIntros (out after _) "[Hx Hq]". by iFrame.
    - iIntros (r) "[Hp Hq] Hr". by iFrame.
  Qed.
End Keyed.
