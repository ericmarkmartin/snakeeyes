From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import Fields IntegerCell.

Section Member.
  Context `{!refinedcG Σ}.

  (* The base expression may cast a local pointer or follow another
     member first. Reuse the same address proofs as read_field. *)
  Lemma wps_store_member sl name l ot P base p v s Q Φ :
    is_Some (index_of (sl_members sl) name) -> p at{sl}ₗ name = l ->
    has_layout_val v (ot_layout ot) ->
    reads_ptr P base p -∗ loc_in_bounds p (ly_size sl) -∗ P -∗ l ↦|ot_layout ot| -∗
    (⌜has_layout_loc l (ot_layout ot)⌝ -∗ P -∗ l ↦ v -∗ WPs s {{ Q, Φ }}) -∗
    WPs (base at{sl} name <-{ot} Val v; s) {{ Q, Φ }}.
  Proof.
    iIntros (Hmember Heq Hv) "#Hread #Hp Hbase Hfield Hnext". wps_bind. wp_bind.
    iApply ("Hread" with "Hbase"). iIntros "Hbase".
    iApply (wp_get_member _ _ p sl with "Hp"); [apply val_to_of_loc|done|].
    iNext. rewrite Heq. iApply (wps_store _ _ _ ot _ _ Hv with "Hfield").
    iIntros (Hl) "Hfield". by iApply ("Hnext" with "[] Hbase Hfield").
  Qed.

  Lemma wps_integer_member sl name l it n P base p v s Q Φ :
    is_Some (index_of (sl_members sl) name) -> p at{sl}ₗ name = l -> val_to_Z v it = Some n ->
    reads_ptr P base p -∗ loc_in_bounds p (ly_size sl) -∗ P -∗ l ↦|it_layout it| -∗
    (P -∗ integer_field l it n -∗ WPs s {{ Q, Φ }}) -∗
    WPs (base at{sl} name <-{IntOp it} Val v; s) {{ Q, Φ }}.
  Proof.
    iIntros (Hmember Heq Hv) "#Hread #Hp Hbase Hfield Hnext".
    iApply (wps_store_member sl name l (IntOp it) with "Hread Hp Hbase Hfield");
      [done|done|exact (val_to_Z_length _ _ _ Hv)|].
    iIntros (Hl) "Hbase Hfield". iApply ("Hnext" with "Hbase").
    iSplit; first done. iExists v. by iFrame.
  Qed.
End Member.
