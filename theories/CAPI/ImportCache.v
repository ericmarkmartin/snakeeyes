From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ImportCache.
From SnakeEyes.Iris Require Import Contract ImportCache.
From SnakeEyes.CAPI Require Import Unary Reference Exception Binding ObjectCall AsciiConversion OptionalObject.

Section Cache.
  Context `{!refinedcG Σ}.
  Context {W O P E : Type}.
  Variable m : cache W O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.
  Variable exception_type : W -> E -> loc.

  Definition table_api (api : loc) :=
    table_spec m runtime pointer_value live address
      (projected_binding (λ _ : unit, Call (Val api) []) id).

  Definition get_api api :=
    get_spec m runtime receiver owned pointer_value (projected_binding (call_ptr api) id).

  Definition add_api api :=
    add_spec m runtime receiver pointer_value live address (projected_binding (call_ptr api) id).

  Definition from_bytes (api : loc) (p : loc * Qp) := call_ptr api p.1.

  Definition bytes_api api :=
    bytes_spec m runtime pointer_value live address name (projected_binding (from_bytes api) id).

  Definition ref_api api :=
    ref_spec m runtime name (object_binding owned (from_bytes api)).

  Definition held := acquired m runtime receiver owned pointer_value.

  Definition checked (add promote : loc) p x w flag : iProp Σ :=
    ((pointer_test flag true ∗ held p x w (val_of_loc NULL_loc)) ∨
     (pointer_test flag false ∗ WP call_ptr add p {{ b,
        WP Call (Val promote) [Val b] {{ held p x w }} }}))%I.

  Definition inspected (check add promote : loc) p x w v : iProp Σ :=
    ((pointer_test v true ∗ held p x w v) ∨
     (pointer_test v false ∗ WP Call (Val check) [] {{ checked add promote p x w }}))%I.

  Lemma wp_start get check add promote p x w :
    get_api get -∗ occurred_spec runtime exception_type check -∗ add_api add -∗
    xnewref_spec runtime owned live address promote -∗
    test_objects owned -∗ test_indicator runtime exception_type -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr get p {{ inspected check add promote p x w }}.
  Proof.
    iIntros "Hget Hcheck Hadd Hpromote Htest Hindicator Hp Hw".
    iPoseProof (test_strong owned with "Htest") as "Htest".
    iPoseProof (test_occurred runtime exception_type check with "Hcheck Hindicator") as "Hcheck".
    iPoseProof (promote_borrow runtime owned live address promote with "Hpromote") as "Hpromote".
    iPoseProof (run_get_or_add m runtime receiver owned pointer_value live address
      pointer_test (projected_binding (call_ptr get) id) (indicator_entry check)
      (projected_binding (call_ptr add) id) (promotion_entry promote) p x w
      with "Hget Hcheck Htest Hadd Hpromote Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[Hhit|[Ht H]]".
    - by iLeft.
    - iRight. iFrame "Ht". iApply (wp_wand with "H"). iIntros (flag) "[[Ht Hnull]|H]".
      + iLeft. iFrame "Ht". iApply "Hnull". iPureIntro. apply val_to_of_loc.
      + by iRight.
  Qed.
End Cache.
