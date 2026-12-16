From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Lookup OptionalStatus.
From SnakeEyes.Iris Require Import Contract Reference OptionalObject Loan Realization.

Section Classify.
  Context {Σ : gFunctors} {V P : Type}.
  Variable test : V -> bool -> iProp Σ.
  Variable inspect : P -> bool -> iProp Σ.
  Variable drop : binding Σ V unit.
  Variable probe : binding Σ unit P.

  (* The runtime tag is unavailable to the client. The second test
     takes place only on the null path. *)
  Definition classifier : binding Σ V Z.
  Proof.
    refine {| run := λ v Φ,
      ((test v true ∗ run drop v (λ _, Φ 1%Z)) ∨
       (test v false ∗ run probe tt (λ p,
         (inspect p true ∗ Φ (-1)%Z) ∨ (inspect p false ∗ Φ 0%Z))))%I |}.
    iIntros (v Φ Ψ) "[[Ht H]|[Ht H]] Hk".
    - iLeft. iFrame "Ht". iApply (run_wand with "H"). iIntros (_) "H". by iApply "Hk".
    - iRight. iFrame "Ht". iApply (run_wand with "H"). iIntros (p) "[[Ht H]|[Ht H]]".
      + iLeft. iFrame "Ht". by iApply "Hk".
      + iRight. iFrame "Ht". by iApply "Hk".
  Defined.

  Lemma realize_classifier :
    realizable drop -> realizable probe -> realizable classifier.
  Proof.
    iIntros (Hd Hp v Φ) "[[_ H]|[_ H]]".
    - iMod (Hd v _ with "H") as (_) "H". by iExists 1%Z.
    - iMod (Hp tt _ with "H") as (p) "[[_ H]|[_ H]]".
      + by iExists (-1)%Z.
      + by iExists 0%Z.
  Qed.

  Context {W O E H : Type}.
  Variable runtime : W -> option O -> option E -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable owns : H -> O -> iProp Σ.
  Variable release : O -> W -> W -> Prop.
  Local Notation strong := (optional_owned denotes owns).
  Local Notation result := (api_result (option O) E).

  (* Keep the single returned occurrence separate from all other
     roots. Its finalizer may change the world before the client
     publishes its status. *)
  Definition service (out : result) : iProp Σ :=
    match out with
    | Returned (Some x) =>
        (∀ v w, strong (Some x) v -∗ runtime w (Some x) None -∗
          run drop v (λ _, ∃ after, ⌜release x w after⌝ ∗ runtime after None None))%I
    | _ => indicator_spec (λ w, runtime w None) inspect probe
    end.

  Theorem run_classifier w (out : result) v :
    let obj := (encode_result id None out).1 in
    test_spec denotes owns test -∗ service out -∗
    strong obj v -∗ runtime w obj (pending out) -∗
    run classifier v (λ z, ⌜z = optional_status out⌝ ∗
      ∃ after, ⌜after_result release out w after⌝ ∗ runtime after None (pending out))%I.
  Proof.
    iIntros (obj) "#Ht Hsvc Hv Hw".
    iDestruct ("Ht" with "Hv") as "[Htest Hv]".
    destruct out as [[x|]|e].
    - iLeft. iFrame "Htest". iApply (run_wand with "(Hsvc Hv Hw)").
      iIntros (_) "H". by iFrame.
    - iRight. iFrame "Htest". iApply (run_wand with "(Hsvc Hw)").
      iIntros (p) "[Hp Hw]". iRight. iFrame "Hp". iSplit; first done.
      iExists w. by iFrame.
    - iRight. iFrame "Htest". iApply (run_wand with "(Hsvc Hw)").
      iIntros (p) "[Hp Hw]". iLeft. iFrame "Hp". iSplit; first done.
      iExists w. by iFrame.
  Qed.
End Classify.
