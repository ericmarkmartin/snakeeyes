From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Effects Reference ObjectCall Temporary.

(* Keep the first result alive while calling a second operation on the
   same input. The input can now have different attributes. Even if
   both calls return the very same object, the second reference is
   preserved when the first result is released. *)
Section Reuse.
  Context {Σ : gFunctors} {W O E P A H V : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable argument : P -> A -> iProp Σ.
  Variable owns : H -> O -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable test : H -> iProp Σ.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable first next : A -> effect W O E.

  Definition owned_test : iProp Σ :=
    (□ ∀ h obj, owns h obj -∗ test h ∗ owns h obj)%I.

  Lemma test_from_loan receiver :
    object_loan receiver owns test -∗ owned_test.
  Proof.
    iIntros "#H !>" (h obj) "Ho".
    iDestruct ("H" with "Ho") as "($ & Hr & Hrestore)". by iApply "Hrestore".
  Qed.

  Definition reuse_post p a w v :=
    (argument p a ∗ owned_post runtime denotes owns
      (chain (first a) (λ obj, cleanup release obj (next a)) w) v)%I.

  Lemma run_reuse_input make invoke drop p a w :
    unary_spec runtime argument first (owned_binding denotes owns make) -∗
    unary_spec runtime argument next (owned_binding denotes owns invoke) -∗
    release_spec runtime denotes owns release drop -∗ owned_test -∗
    argument p a -∗ runtime w None -∗
    run make p (λ v,
      (⌜denotes v None⌝ ∗ ∀ z, ⌜denotes z None⌝ -∗ reuse_post p a w z) ∨
      (∃ h, ⌜denotes v (Some h)⌝ ∗ test h ∗
        run invoke p (λ r, ⌜∃ value, denotes r value⌝ ∗ run drop v (λ _, reuse_post p a w r))))%I.
  Proof.
    iIntros "#Hfirst #Hnext Hdrop #Htest Hp Hw".
    iApply (run_temporary runtime owns owns denotes test release make invoke drop
      (λ _, p) p w (argument p a) (first a) (λ _, next a) (reuse_post p a w)
      with "(Hfirst Hp Hw) Hdrop [] [] []").
    - iIntros "!>" (h obj) "Ho". iDestruct ("Htest" with "Ho") as "[$ $]". auto.
    - iIntros (h obj mid _) "Ho Hp Hw".
      iApply (run_effect_frame with "Ho"). by iApply ("Hnext" with "Hp Hw").
    - iIntros (v) "Hp Hout". by iFrame.
  Qed.
End Reuse.
