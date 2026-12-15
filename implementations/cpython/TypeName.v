From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import Fields.

Local Open Scope string_scope.

(* Checked, fixed-arity adapters for PyErr_Format with one name. The
   caller supplies the exact format bytes and the exception effect. *)
Definition type_name_call (report cell format : loc) sl e :=
  Call (Val report) [(use{PtrOp} (Val cell))%E; AddrOf (Val format);
    (use{PtrOp} (e at{sl} "tp_name"))%E].

Section Name.
  Context `{!refinedcG Σ}.

  Lemma wp_type_name_call (report cell format : loc) sl e P t exc name q (Φ : val -> iProp Σ) :
    is_Some (index_of (sl_members sl) "tp_name") -> has_layout_loc cell void* ->
    reads_ptr P e t -∗ P -∗ cell ↦{q} val_of_loc exc -∗ ptr_field t sl "tp_name" name -∗
    (P -∗ cell ↦{q} val_of_loc exc -∗ ptr_field t sl "tp_name" name -∗
      WP Call (Val report) [Val exc; Val format; Val name] {{ Φ }}) -∗
    WP type_name_call report cell format sl e {{ Φ }}.
  Proof.
    iIntros (Hfield Hcell) "#Htype HP Hcell Hname Hnext".
    iPoseProof (read_field _ _ _ _ _ name Hfield with "Htype") as "#Hread".
    rewrite /type_name_call. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Hcell");
      [by right|apply val_to_of_loc|done|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Hcell". rewrite mem_cast_id_loc /AddrOf. iApply @wp_value.
    iApply ("Hread" with "[$HP $Hname]"). iIntros "[HP Hname]".
    by iApply ("Hnext" with "HP Hcell Hname").
  Qed.
End Name.
