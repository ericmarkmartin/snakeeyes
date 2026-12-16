From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed StringMutation.
From SnakeEyes.CPython Require Import Fields SequenceCheck SizeDispatch TruthDispatch TypeChecks
  IndexBounds UnicodeCells UnicodeClass UnicodeMaximum UnicodeModifiable UnicodeWriteFrame
  UnicodeWriteGuard UnicodeWriteSlot UnicodeWriteLimit UnicodeWrite.

Local Open Scope Z_scope.

Definition unhashed t c := WriteInfo t 1 (-1) (class_state c).

Lemma unhashed_modifiable m c : modifiable m (unhashed (mo_base m) c) = true.
Proof.
  have Ht : same_type (mo_base m) (mo_base m) = true
    by rewrite /same_type bool_decide_eq_true.
  destruct c; exact Ht.
Qed.

Lemma unhashed_compact flags c :
  feature flags (1 ≪ 28) = true -> write_rejected flags (class_state c) = false.
Proof. intros Hf. rewrite /write_rejected Hf. by destruct c. Qed.

Section Mutable.
  Context `{!refinedcG Σ}.

  Lemma valid_integer_field p sl name it n (R : iProp Σ) :
    ⊢ valid_pointer (int_field p sl name it n ∗ R) p.
  Proof.
    iIntros "!> [(#Hb & _ & %q & %v & %Hv & Hv) _]".
    iSplit; first by iApply (loc_in_bounds_shorten with "Hb"); lia.
    iApply (alloc_alive_loc_mono (p at{sl}ₗ name)); first done.
    iApply (heap_mapsto_alive with "Hv"). rewrite (val_to_Z_length _ _ _ Hv).
    by apply Nat.pow_nonzero.
  Qed.

  Definition mutable_text p t c flags data :=
    (⌜feature flags (1 ≪ 28) = true⌝ ∗
      write_header p (unhashed t c) flags (Z.of_nat (length data)) ∗
      unicode_cells p c data)%I.

  (* Exact, uniquely owned compact strings with no cached hash or
     intern status need no error services on a valid write. *)
  Theorem wp_write_mutable e m links api p iv cv i ch c flags data :
    val_to_Z iv i64 = Some i -> val_to_Z cv u32 = Some ch ->
    in_range i (Z.of_nat (length data)) = true -> ch ≤ class_limit c ->
    write_entries e m links api c -∗ mutable_text p (mo_base m) c flags data -∗
    WP unicode_write api p iv cv {{ v, ⌜val_to_Z v i32 = Some 0⌝ ∗
      mutable_text p (mo_base m) c flags (replace_at data i (Some ch)) }}.
  Proof.
    iIntros (Hi Hch Hin Hwidth) "Hentries (%Hflags & Hheader & Hcells)".
    iApply (wp_PyUnicode_WriteChar e m links api p iv cv i ch (unhashed (mo_base m) c)
      flags (Z.of_nat (length data)) emp c _ Hi Hch with "Hentries").
    rewrite /write_access /write_problem (unhashed_compact _ c Hflags) Hin /modify_error
      unhashed_modifiable /width_error decide_False; last lia.
    iFrame "Hheader". iSplit; first by iPureIntro; lia.
    iSplitR; first done. iSplitR.
    { iSplit; first by iPureIntro; apply new_write_class.
      iSplit; iApply valid_integer_field. }
    iDestruct (unicode_cells_at _ _ _ _ Hin with "Hcells") as "[$ Hclose]".
    iIntros "[Hheader _] Hcell". iSplit; first done.
    iPoseProof ("Hclose" with "Hcell") as "Hcells".
    rewrite /mutable_text. iFrame "Hcells". iSplit; first done.
    have Hlen : length (replace_at data i (Some ch)) = length data.
    { rewrite /in_range bool_decide_eq_true in Hin.
      rewrite /replace_at -insert_take_drop; last lia. by rewrite length_insert. }
    by rewrite Hlen.
  Qed.
End Mutable.
