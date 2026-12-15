From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Ssize.
From SnakeEyes.CPython Require Import Fields SequenceCheck Payload ListAppendCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma list_write_layout :
  ly_size struct_listobject = 40%nat /\
  ly_size struct_varobject = 24%nat /\
  offset_of (sl_members struct_varobject) "ob_size" = Some 16%nat /\
  offset_of (sl_members struct_listobject) "ob_item" = Some 24%nat /\
  offset_of (sl_members struct_listobject) "allocated" = Some 32%nat.
Proof. done. Qed.

Section ListCells.
  Context `{!refinedcG Σ}.

  (* Keep the entire writable cell across reads. The public read-only
     predicates hide the fraction and would lose the right to store. *)
  Definition list_number (p : loc) (sl : struct_layout) name n : iProp Σ :=
    (loc_in_bounds p (ly_size sl) ∗ number (p at{sl}ₗ name) n)%I.
  Definition list_size_cell p n := list_number p struct_varobject "ob_size" n.
  Definition list_capacity p n := list_number p struct_listobject "allocated" n.
  Definition list_items (p : loc) base : iProp Σ :=
    (loc_in_bounds p (ly_size struct_listobject) ∗
      ⌜has_layout_loc (p at{struct_listobject}ₗ "ob_item") void*⌝ ∗
      (p at{struct_listobject}ₗ "ob_item") ↦ val_of_loc base)%I.

  Lemma list_size_readonly p n : list_size_cell p n -∗ var_size p n.
  Proof.
    iIntros "[#Hp Hn]". iDestruct "Hn" as (v [Hl Hv]) "Hv".
    iFrame "Hp". iSplit; first done. iExists 1%Qp, v. by iFrame.
  Qed.

  Lemma list_items_readonly p base :
    list_items p base -∗ ptr_field p struct_listobject "ob_item" base.
  Proof.
    iIntros "(#Hp & %Hl & Hb)". iFrame "Hp". iSplit; first done. by iExists 1%Qp.
  Qed.

  Lemma list_number_range p sl name n : list_number p sl name n -∗ ⌜n ∈ i64⌝.
  Proof.
    iIntros "[_ Hn]". iDestruct "Hn" as (v [_ Hv]) "_". iPureIntro.
    exact (val_to_Z_in_range _ _ _ Hv).
  Qed.

  Lemma read_list_number P e p sl name n :
    is_Some (index_of (sl_members sl) name) ->
    reads_ptr P e p -∗
    reads_size (P ∗ list_number p sl name n) (use{IntOp i64} (e at{sl} name))%E n.
  Proof.
    intros Hname. iIntros "#Hread !>" (Φ) "(HP & #Hp & Hn) HΦ".
    iDestruct "Hn" as (v [Hl Hv]) "Hv".
    wp_bind. iApply ("Hread" with "HP"). iIntros "HP". wp_bind.
    iApply (wp_get_member with "Hp"); [apply val_to_of_loc|done|]. iNext.
    iApply (wp_int_local _ _ _ _ _ Hl Hv with "Hv"). iIntros "Hv".
    iApply ("HΦ" with "[] [$HP Hv]"); first done. iFrame "Hp". iExists v. by iFrame.
  Qed.

  Lemma read_list_items P e p base :
    reads_ptr P e p -∗ reads_ptr (P ∗ list_items p base)
      (use{PtrOp} (e at{struct_listobject} "ob_item"))%E base.
  Proof.
    iIntros "#Hread !>" (Φ) "(HP & #Hp & %Hl & Hb) HΦ".
    wp_bind. iApply ("Hread" with "HP"). iIntros "HP". wp_bind.
    iApply (wp_get_member with "Hp"); [apply val_to_of_loc|by eexists|]. iNext.
    iApply (wp_ptr_local _ _ _ Hl with "Hb"). iIntros "Hb".
    iApply ("HΦ" with "[$HP Hb]"). by iFrame "Hp Hb".
  Qed.

  Lemma wps_list_number P e p sl name n v m blocks Φ s :
    is_Some (index_of (sl_members sl) name) -> val_to_Z v i64 = Some m ->
    reads_ptr P e p -∗ P -∗ list_number p sl name n -∗
    (P -∗ list_number p sl name m -∗ WPs s {{ blocks, Φ }}) -∗
    WPs (e at{sl} name <-{IntOp i64} Val v; s) {{ blocks, Φ }}.
  Proof.
    iIntros (Hname Hv) "#Hread HP [#Hp Hn] Hs".
    wps_bind. wp_bind. iApply ("Hread" with "HP"). iIntros "HP".
    iApply (wp_get_member with "Hp"); [apply val_to_of_loc|done|]. iNext.
    iPoseProof (number_layout with "Hn") as "Hn".
    iApply (wps_store _ _ _ (IntOp i64) with "Hn"); first exact (val_to_Z_length _ _ _ Hv).
    iIntros (Hl) "Hv". iApply ("Hs" with "HP [Hv]"). iFrame "Hp". iExists v. by iFrame.
  Qed.

  Lemma wps_list_items P e p base (new : loc) blocks Φ s :
    reads_ptr P e p -∗ P -∗ list_items p base -∗
    (P -∗ list_items p new -∗ WPs s {{ blocks, Φ }}) -∗
    WPs (e at{struct_listobject} "ob_item" <-{PtrOp} Val new; s) {{ blocks, Φ }}.
  Proof.
    iIntros "#Hread HP (#Hp & %Hl & Hb) Hs". set v := val_of_loc new.
    wps_bind. wp_bind. iApply ("Hread" with "HP"). iIntros "HP".
    iApply (wp_get_member with "Hp"); [apply val_to_of_loc|by eexists|]. iNext.
    iPoseProof (forget_pointer _ _ Hl with "Hb") as "Hb".
    iApply (wps_store _ _ _ PtrOp with "Hb"); first apply val_of_loc_n_length.
    iIntros (_) "Hb". iApply ("Hs" with "HP [Hb]"). by iFrame "Hp Hb".
  Qed.

  Lemma read_list_size api p n :
    fntbl_entry api impl_Py_SIZE -∗ reads_size (list_size_cell p n) (call_ptr api p) n.
  Proof.
    iIntros "#Hfn !>" (Φ) "Hsize HΦ".
    iApply (wp_pointer_blocks "ob" with "Hfn"); try done.
    iIntros (a Ha) "Ha". iApply wps_goto; first done. iNext. rewrite /subst_stmt /subst_l /subst /=.
    iPoseProof (read_local a p Ha) as "#Harg".
    iPoseProof (read_cast with "Harg") as "#Hcast".
    iPoseProof (read_list_number _ _ _ struct_varobject "ob_size" n
      ltac:(by eexists) with "Hcast") as "#Hread".
    wps_bind. iApply ("Hread" with "[$Ha $Hsize]"). iIntros (v Hv) "[Ha Hsize]".
    iApply wps_return. iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    by iApply ("HΦ" with "[] Hsize").
  Qed.
End ListCells.
