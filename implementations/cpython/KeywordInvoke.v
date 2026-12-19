From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch Ternary.
From SnakeEyes.CPython Require Import ReferenceWrappers CheckCallFrame KeywordFrame
  KeywordCount KeywordProtocol.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Invoke.
  Context `{!refinedcG Σ}.

  Definition kr_pending r t p result :=
    (kr_thread r ↦ val_of_loc t ∗ kr_function r ↦|void*| ∗ kr_callable r ↦ val_of_loc p ∗
     kr_count r ↦|it_layout i64| ∗ kr_values r ↦|void*| ∗ kr_names r ↦|void*| ∗
     kr_result r ↦ result)%I.

  Lemma wps_kw_check r check blocks t p result Φ Ψ :
    kr_layout r -> is_Some (val_to_loc result) ->
    kr_pending r t p result -∗ WP check_call check t p result NULL_loc {{ Φ }} -∗
    (∀ ret, kr_clear r -∗ Φ ret -∗ Ψ ret) -∗
    WPs Return (kw_check_expr check r) {{ blocks, Ψ }}.
  Proof.
    iIntros ((Ht & _ & Hp & _ & _ & _ & Hr) [ptr Hptr])
      "(Ht & Hf & Hp & Hn & Hargs & Hnames & Hr) Hcheck Hnext".
    rewrite /kw_check_expr. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ht with "Ht"). iIntros "Ht".
    iApply (wp_ptr_local _ _ _ Hp with "Hp"). iIntros "Hp".
    iApply (wp_reference_load _ _ _ _ Hr Hptr with "Hr"). iIntros "Hr". iApply @wp_value.
    iPoseProof (forget_reference _ _ _ Hr Hptr with "Hr") as "Hr".
    iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht".
    iPoseProof (forget_pointer _ _ Hp with "Hp") as "Hp".
    iApply (wp_wand with "Hcheck"). iIntros (result') "Hout". iApply wps_return.
    by iApply ("Hnext" with "[$Ht $Hf $Hp $Hn $Hargs $Hnames $Hr] Hout").
  Qed.

  Lemma wps_kw_invoke dict check r blocks next t fn p array names v n Φ Ψ :
    kr_layout r -> val_to_Z v i64 = Some n -> 0 ≤ n ->
    kr_params r t fn p -∗ kr_count r ↦ v -∗
    kr_values r ↦ val_of_loc array -∗ kr_names r ↦ val_of_loc names -∗
    kr_result r ↦|void*| -∗ kw_invoke dict check t fn p array names v n Φ -∗
    (∀ result, ⌜is_Some (val_to_loc result)⌝ -∗ kr_pending r t p result -∗
      WP check_call check t p result NULL_loc {{ Φ }} -∗ WPs next {{ blocks, Ψ }}) -∗
    WPs (Val (kr_result r) <-{PtrOp} kw_invoke_expr r;
      expr: kw_free_expr dict r; next) {{ blocks, Ψ }}.
  Proof.
    iIntros ((_ & Hf & Hp & Hn & Ha & Hk & _) Hv Hpos)
      "(Ht & Hf & Hp) Hn Ha Hk Hr Hinvoke Hnext".
    rewrite /kw_invoke_expr /kw_free_expr. wps_bind. iApply wp_call_bind.
    iApply (wp_ptr_local _ _ _ Hf with "Hf"). iIntros "Hf".
    iApply (wp_ptr_local _ _ _ Hp with "Hp"). iIntros "Hp".
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_kw_flagged _ _ _ _ Hn Hv Hpos with "Hn"). iIntros (raw Hraw) "Hn".
    iApply (wp_ptr_local _ _ _ Hk with "Hk"). iIntros "Hk".
    iApply (wp_wand with "(Hinvoke [])"); first done.
    iIntros (result) "[%Hresult Hfree]".
    iApply (wps_store _ _ _ PtrOp with "Hr"); first exact (val_to_loc_length _ Hresult).
    iIntros (_) "Hr". wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_int_local _ _ _ _ _ Hn Hv with "Hn"). iIntros "Hn".
    iApply (wp_ptr_local _ _ _ Hk with "Hk"). iIntros "Hk".
    iPoseProof (forget_pointer _ _ Hf with "Hf") as "Hf".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hk with "Hk") as "Hk".
    iPoseProof (forget_int _ _ _ _ Hn Hv with "Hn") as "Hn".
    iApply (wp_wand with "Hfree"). iIntros (ignored) "Hcheck".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    by iApply ("Hnext" with "[] [$Ht $Hf $Hp $Hn $Ha $Hk $Hr] Hcheck").
  Qed.
End Invoke.
