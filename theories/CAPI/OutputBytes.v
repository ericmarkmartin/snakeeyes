From caesium Require Import proofmode.

Section Output.
  Context `{!refinedcG Σ}.

  (* The output cell always exists. A caller can remember every byte
     of its initial contents, or require only a writable layout. *)
  Definition output_bytes (ly : layout) (original : option val) (p : loc) : iProp Σ :=
    match original with
    | None => (p ↦|ly|)%I
    | Some v => (⌜has_layout_val v ly⌝ ∗ ⌜has_layout_loc p ly⌝ ∗ p ↦ v)%I
    end.

  Lemma output_bytes_storage ly original p :
    output_bytes ly original p -∗ p ↦|ly|.
  Proof.
    destruct original as [v|]; last by iIntros "$".
    iIntros "H". by iExists v.
  Qed.

  Lemma output_bytes_unknown ly p :
    output_bytes ly None p ⊣⊢ ∃ v, output_bytes ly (Some v) p.
  Proof. done. Qed.

  Lemma remember_pointer p q :
    has_layout_loc p void* -> p ↦ val_of_loc q -∗
    output_bytes void* (Some (val_of_loc q)) p.
  Proof. iIntros (Hp) "H". iFrame "H". iSplit; last done. iPureIntro. apply val_of_loc_n_length. Qed.
End Output.
