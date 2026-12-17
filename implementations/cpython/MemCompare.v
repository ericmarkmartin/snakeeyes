From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import ASCIIMask.

Local Open Scope Z_scope.

Definition byte_order (xs ys : list byte) := compare_text (byte_val <$> xs) (byte_val <$> ys).

Lemma cmp_equal s t : compare_text s t = 0 ↔ s = t.
Proof.
  induction s as [|a s IH] in t |- *; destruct t as [|b t]; first done;
    [split; discriminate|split; discriminate|].
  simpl. destruct (Z.ltb_spec a b); first split; [discriminate|by intros [=]; lia|].
  destruct (Z.ltb_spec b a); first split; [discriminate|by intros [=]; lia|].
  have -> : a = b by lia. rewrite IH. split; [by intros ->|by intros [=]].
Qed.

Lemma bytes_equal xs ys :
  byte_order xs ys = 0 ↔ scan_bytes xs = scan_bytes ys.
Proof.
  rewrite /byte_order cmp_equal /scan_bytes.
  induction xs as [|a xs IH] in ys |- *; destruct ys as [|b ys]; first done;
    [split; discriminate|split; discriminate|].
  rewrite !fmap_cons. split.
  - intros [= Hab Htail]. apply byte_eq in Hab. rewrite Hab (proj1 (IH ys) Htail). done.
  - intros [= -> Htail]. rewrite (proj2 (IH ys) Htail). done.
Qed.

Definition mem_compare_call (api a b : loc) (n : val) := Call (Val api) [Val a; Val b; Val n].

Section Library.
  Context `{!refinedcG Σ}.

  (* The C library specifies a sign. In particular, a caller may
     only test the sign or equality without an extra assumption.
     Read-only fractions permit overlapping ranges. *)
  Definition mem_compare api :=
    (□ ∀ a b n α β xs ys, ⌜length xs = length ys⌝ -∗
      ⌜val_to_Z n u64 = Some (Z.of_nat (length xs))⌝ -∗
      a ↦{α} scan_bytes xs -∗ b ↦{β} scan_bytes ys -∗
      WP mem_compare_call api a b n {{ v, a ↦{α} scan_bytes xs ∗ b ↦{β} scan_bytes ys ∗
        ∃ z, ⌜val_to_Z v i32 = Some z ∧ Z.sgn z = byte_order xs ys⌝ }})%I.
End Library.
