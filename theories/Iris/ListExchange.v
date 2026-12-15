From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Indexed ListExchange.
From SnakeEyes.Iris Require Import Contract Effects Reference Array ReuseInput.

Section Client.
  Context {Σ : gFunctors} {W O E H V I : Type}.
  Variable table : array_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owns : H -> O -> iProp Σ.
  Variable index : I -> Z -> Prop.
  Variable denotes : V -> option H -> Prop.
  Variable test : H -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> H.
  Variable argument : H -> option O -> iProp Σ.
  Variable retained : option O -> H -> iProp Σ.

  Definition exchange_post p q x xs n y w v :=
    (argument q (Some y) ∗ receiver p x ∗
      owned_post runtime denotes owns (exchange table x xs n y w) v)%I.

  (* The acquired old reference is outside the resources lent to the
     setter. It is returned independently of the setter's release effects. *)
  Lemma run_exchange get inc set p i q x xs n y w :
    index i n -> contents table ListPayload w x = Some xs ->
    read_spec table runtime receiver owns index denotes live address ListPayload true get -∗
    retain_spec runtime argument retained inc -∗
    list_set_spec table runtime receiver index retained set -∗
    owned_test owns test -∗ receiver p x -∗ argument q (Some y) -∗ runtime w None -∗
    run get (p,i) (λ v,
      (⌜denotes v None⌝ ∗ exchange_post p q x xs n y w v) ∨
      (∃ h, ⌜denotes v (Some h)⌝ ∗ test h ∗
        run inc q (λ _, run set (p,i,q) (λ status,
          ⌜status = Returned tt⌝ ∗ exchange_post p q x xs n y w v))))%I.
  Proof.
    iIntros (Hi Hxs) "#Hget Hinc Hset #Htest Hp Hq Hw".
    iPoseProof ("Hget" $! p i xs x w n with "[//] [//] Hp Hw") as "H".
    iApply (run_wand with "H"). iIntros (v) "[Hp H]".
    iDestruct "H" as ([old|e] after Hread) "[[_ Hr] Hw]".
    - apply read_success in Hread as [Hhit ->].
      iDestruct "Hr" as (h Hh) "Howned".
      iDestruct ("Htest" with "Howned") as "[Hguard Howned]".
      iRight. iExists h. iFrame "Hguard". iSplit; first done.
      iPoseProof (run_retain_set table runtime receiver index argument retained
        inc set p i q xs x y w n Hi Hxs with "Hinc Hset Hp Hq Hw") as "H".
      iApply (run_wand inc with "H"). iIntros (_) "H".
      iApply (run_wand set with "H"). iIntros (status) "H".
      iDestruct "H" as (last Hset) "[[Hq Hp] Hw]".
      destruct (write_after_hit table x xs n y w old status last Hhit Hset) as [-> Hdone].
      iSplit; first done. iFrame "Hq Hp".
      iExists (Returned old),last. iSplit; first done.
      iSplitL "Howned"; first by iExists h; iFrame. done.
    - iDestruct "Hr" as %Hnull. iLeft. iSplit; first done.
      iFrame "Hq Hp". iExists (Raised e),after.
      iSplit; first by iPureIntro; apply read_error. by iFrame.
  Qed.
End Client.
