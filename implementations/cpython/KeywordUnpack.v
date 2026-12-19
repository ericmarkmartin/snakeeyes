From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import Fields BufferMethods VectorDictFrame KeywordFrame KeywordProtocol.

Local Open Scope string_scope.

Definition kw_unpack_expr dict r input k :=
  Call (Val (vk_unpack dict)) [(use{PtrOp} (Val (kr_thread r)))%E; input;
    (use{IntOp i64} (Val (kr_count r)))%E; (use{PtrOp} (Val k))%E;
    AddrOf (Val (kr_names r))].

Section Unpack.
  Context `{!refinedcG Σ}.

  (* The input may be a borrowed interior tuple address or a separate
     array. Both implementations check the returned array before using
     kwnames. In particular they never inspect that local on failure. *)
  Lemma wps_kw_unpack dict check r input P k t fn p args kwargs v n
      blocks join bad ok Φ Ψ :
    kr_layout r -> has_layout_loc k void* -> val_to_Z v i64 = Some n ->
    reads_ptr P input args -∗ P -∗ k ↦ val_of_loc kwargs -∗
    kr_params r t fn p -∗ kr_count r ↦ v -∗ kr_temps r -∗
    kw_unpack dict check t fn p args kwargs v n Φ -∗
    ((P -∗ k ↦|void*| -∗ kr_clear r -∗ Φ (val_of_loc NULL_loc) -∗ WPs bad {{ blocks, Ψ }}) ∧
     (∀ array names, P -∗ k ↦|void*| -∗ kr_params r t fn p -∗ kr_count r ↦ v -∗
       kr_values r ↦ val_of_loc array -∗ kr_names r ↦ val_of_loc names -∗ kr_result r ↦|void*| -∗
       kw_invoke dict check t fn p array names v n Φ -∗ WPs ok {{ blocks, Ψ }})) -∗
    WPs (Val (kr_values r) <-{PtrOp} kw_unpack_expr dict r input k;
      if{IntOp i32, join}: BinOp (EqOp i32) PtrOp PtrOp (use{PtrOp} (Val (kr_values r))) (Val NULL_loc)
        then bad else ok) {{ blocks, Ψ }}.
  Proof.
    iIntros (Hl Hk Hv) "#Hread HP Hk (Ht & Hf & Hp) Hn (Hargs & Hnames & Hr) Hrun Hnext".
    pose proof Hl as (Ht & _ & _ & Hn & Ha & Hnames & _).
    rewrite /kw_unpack_expr /AddrOf. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ht with "Ht"). iIntros "Ht".
    iApply ("Hread" with "HP"). iIntros "HP".
    iApply (wp_int_local _ _ _ _ _ Hn Hv with "Hn"). iIntros "Hn".
    iApply (wp_ptr_local _ _ _ Hk with "Hk"). iIntros "Hk". iApply @wp_value.
    iPoseProof (forget_pointer _ _ Hk with "Hk") as "Hk".
    iApply (wp_wand with "(Hrun [] Hnames)"); first done.
    iIntros (ret) "Hloaded". iDestruct "Hloaded" as "[(-> & Hnames & Hout)|Hloaded]".
    - iApply (wps_store _ _ _ PtrOp with "Hargs"); first apply val_of_loc_n_length.
      iIntros (_) "Hargs". wps_bind. iApply wp_left_operand.
      iApply (wp_ptr_local _ _ _ Ha with "Hargs"). iIntros "Hargs".
      iApply (wp_pointer_null with "[]"); first iApply wp_if_precond_null.
      rewrite (bool_decide_true (NULL_loc = NULL_loc)); last done.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iPoseProof (forget_pointer _ _ Ha with "Hargs") as "Hargs".
      iPoseProof (kr_forget _ _ _ _ _ _ Hl Hv with "[$Ht $Hf $Hp] Hn [$Hargs $Hnames $Hr]") as "Hclear".
      iDestruct "Hnext" as "[Hfail _]". by iApply ("Hfail" with "HP Hk Hclear Hout").
    - iDestruct "Hloaded" as (array names) "(-> & #Hb & Hnames & Hinvoke)".
      iApply (wps_store _ _ _ PtrOp with "Hargs"); first apply val_of_loc_n_length.
      iIntros (_) "Hargs". wps_bind. iApply wp_left_operand.
      iApply (wp_ptr_local _ _ _ Ha with "Hargs"). iIntros "Hargs".
      iApply (wp_test_nonnull with "Hb"). iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      iDestruct "Hnext" as "[_ Hsuccess]".
      by iApply ("Hsuccess" with "HP Hk [$Ht $Hf $Hp] Hn Hargs Hnames Hr Hinvoke").
  Qed.
End Unpack.
