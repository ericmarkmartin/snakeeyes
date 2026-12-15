From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Protocol.
From SnakeEyes.Iris Require Import Contract.
Require SnakeEyes.Iris.Protocol.
From SnakeEyes.CAPI Require Import Unary Binding Status.

Section Protocol.
  Context `{!refinedcG Σ}.
  Context {World Object Exception : Type}.
  Variable capabilities : World -> Object -> capability -> bool.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver : loc -> Object -> iProp Σ.

  Definition check_post check p o w err v : iProp Σ :=
    (⌜val_to_Z v i32 = Some (if supports check (capabilities w o) then 1 else 0)⌝ ∗
     receiver p o ∗ runtime w err)%I.

  Definition check_spec check (api : loc) : iProp Σ :=
    (□ ∀ p o w err, receiver p o -∗ runtime w err -∗
        WP call_ptr api p {{ check_post check p o w err }})%I.
  Definition check_entry api : binding Σ loc bool :=
    caesium_binding (call_ptr api) (λ v b, val_to_Z v i32 = Some (bool_code b)).

  Lemma check_post_equiv check p o w err v :
    check_post check p o w err v ⊣⊢
    ∃ b, ⌜val_to_Z v i32 = Some (bool_code b)⌝ ∗
      Iris.Protocol.check_post capabilities runtime receiver check p o w err b.
  Proof.
    iSplit.
    - iIntros "(%Hv & Hp & Hw)". iExists (supports check (capabilities w o)).
      rewrite /Iris.Protocol.check_post. by iFrame.
    - iIntros "H". iDestruct "H" as (b Hv ->) "[$ $]". done.
  Qed.

  Lemma check_spec_equiv check api :
    check_spec check api ⊣⊢
    Iris.Protocol.check_spec capabilities runtime receiver check (check_entry api).
  Proof.
    iSplit; iIntros "#H !>" (p o w err) "Hp Hw";
      iApply (wp_wand with "(H Hp Hw)"); iIntros (v) "Hpost";
      by rewrite check_post_equiv.
  Qed.

  Lemma wp_index_number_calls index number p o w err :
    check_spec CheckIndex index -∗ check_spec CheckNumber number -∗
    receiver p o -∗ runtime w err -∗
    WP call_ptr index p {{ v, ∃ b, ⌜val_to_Z v i32 = Some (bool_code b)⌝ ∗
      (if b then WP call_ptr number p {{ check_post CheckIndex p o w err }}
       else check_post CheckIndex p o w err (i2v 0 i32)) }}.
  Proof.
    rewrite !check_spec_equiv. iIntros "Hindex Hnumber Hp Hw".
    iPoseProof (Iris.Protocol.run_index_number capabilities runtime receiver
      (check_entry index) (check_entry number) p o w err with "Hindex Hnumber Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H". iDestruct "H" as (b Hv) "H".
    iExists b. iSplit; first done. destruct b.
    - iApply (wp_wand with "H"). iIntros (r) "Hpost". by rewrite check_post_equiv.
    - rewrite check_post_equiv. iExists false. iFrame. iPureIntro. apply (i2v_bool_Some false).
  Qed.
End Protocol.
