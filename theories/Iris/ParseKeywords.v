From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Indexed ParseArgs ParseKeywords.
From SnakeEyes.Iris Require Import Contract ParseArgs.

Section Keywords.
  Context {Σ : gFunctors} {W O E H F N A P V : Type}.
  Variable m : keyword_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable storage : output_ops Σ W O P V.
  Variable reference : H -> option O -> iProp Σ.
  Variable name : F -> text -> iProp Σ.
  Variable table : N -> list text -> iProp Σ.
  Variable cursor : A -> list P -> iProp Σ.
  Local Notation operation := (binding Σ (H * H * F * N * A * list P) (report O E)).

  Definition keyword_spec n (entry : operation) :=
    (□ ∀ h k f ns a ps vs p bytes names arg kw w,
      ⌜checked m p bytes names w kw ∧ arity p = n ∧ length ps = n⌝ -∗
      reference h arg -∗ reference k kw -∗ name f bytes -∗ table ns names -∗
      cursor a ps -∗ before storage ps vs -∗ runtime w None -∗
      run entry (h,k,f,ns,a,ps) (λ out,
        reference h arg ∗ reference k kw ∗ name f bytes ∗ table ns names ∗ cursor a ps ∗
        result_post runtime storage (parse_keywords m p names arg kw) w ps vs out))%I.

  Lemma run_sparse entry h k f ns a ps vs bytes t d x z w :
    checked m (Pattern 1 2 0) bytes sparse_names w (Some d) -> length ps = 3%nat ->
    contents (arrays (parser_ops m)) TuplePayload w t = Some [x] ->
    dictionary m w d = Some [(Some [122%Z],z)] ->
    keyword_spec 3 entry -∗ reference h (Some t) -∗ reference k (Some d) -∗
    name f bytes -∗ table ns sparse_names -∗ cursor a ps -∗ before storage ps vs -∗
    runtime w None -∗
    run entry (h,k,f,ns,a,ps) (λ out,
      reference h (Some t) ∗ reference k (Some d) ∗ name f bytes ∗ table ns sparse_names ∗
      cursor a ps ∗ ∃ after, ⌜sparse_result m w x z out after⌝ ∗
        result_slots storage w ps vs out after ∗ runtime after (pending (status out)))%I.
  Proof.
    iIntros (Hok Hlen Ht Hd) "#Hapi Hh Hk Hf Hns Ha Hp Hw".
    iPoseProof ("Hapi" $! h k f ns a ps vs (Pattern 1 2 0) bytes sparse_names (Some t) (Some d) w
      with "[] Hh Hk Hf Hns Ha Hp Hw") as "H"; first done.
    iApply (run_wand with "H"). iIntros (out) "($ & $ & $ & $ & $ & H)".
    iDestruct "H" as (after Hresult) "[Hp Hw]". iExists after. iFrame.
    iPureIntro. by apply (sparse_outcomes _ t d _ _ _ _ _ Ht Hd).
  Qed.
End Keywords.
