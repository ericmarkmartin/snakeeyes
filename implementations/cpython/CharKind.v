From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import UnicodeCharCode UnicodeState.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition kind_bits n := Z.land (n ≫ 2) 7.

(* The pinned low byte has two interning bits, then the three kind
   bits, then compact, ASCII and static-allocation flags. *)
Lemma packed_kind interned kind flags :
  0 ≤ interned < 4 -> 0 ≤ kind < 8 ->
  kind_bits (interned + 4 * kind + 32 * flags) = kind.
Proof.
  intros Hint Hkind. rewrite /kind_bits Z.shiftr_div_pow2; last done.
  change 7 with (Z.ones 3). rewrite Z.land_ones; last done.
  change (2 ^ 2) with 4. change (2 ^ 3) with 8.
  have -> : (interned + 4 * kind + 32 * flags) / 4 = kind + 8 * flags.
  { symmetry. apply Z.div_unique with interned; lia. }
  symmetry. apply Z.mod_unique with flags; lia.
Qed.

Section Kind.
  Context `{!refinedcG Σ}.

  Definition unicode_kind p k :=
    (∃ q v n, ⌜val_to_Z v u8 = Some n ∧ kind_bits n = k⌝ ∗ (p +ₗ 32) ↦{q} v)%I.

  Lemma state_kind p n :
    state_byte p n -∗ unicode_kind p (kind_bits n).
  Proof. iIntros "(%q & %v & %Hv & Hbyte)". iExists q, v, n. by iFrame. Qed.

  (* Keep a share so a loan describing only the kind still returns the
     same state byte, including all other flags. *)
  Lemma state_kind_loan p n :
    state_byte p n -∗ unicode_kind p (kind_bits n) ∗
      (unicode_kind p (kind_bits n) -∗ state_byte p n).
  Proof.
    iIntros "Hstate". iDestruct (state_byte_share with "Hstate") as "[Hstate Hkeep]".
    iSplitL "Hstate"; first by iApply state_kind.
    iIntros "(%q & %v & %m & %H & Hbyte)". destruct H as [Hv _].
    iAssert (state_byte p m) with "[Hbyte]" as "Hreturned"; first by iExists q, v; iFrame.
    iDestruct (state_byte_agree with "Hkeep Hreturned") as %->. done.
  Qed.

  (* This is the generated representation-byte accessor, checked against
     state.kind in the native build. Only the first byte is inspected. *)
  Theorem wp_kind_state_from api p n (P : iProp Σ) :
    state_access p n P -∗
    fntbl_entry api impl_snakeeyes_unicode_kind -∗ P -∗
    WP call_ptr api p {{ r, ⌜val_to_Z r i32 = Some (kind_bits n)⌝ ∗ P }}.
  Proof.
    iIntros "#Hloan Hfn Hstate".
    iApply (wp_unary _ _ "unicode" with "Hfn"). iIntros (a blocks Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply (wp_state_bits_from _ _ _ 2 7 _ _ Ha with "Hloan Ha Hstate"); [lia|done|done|].
    iIntros (r Hr) "Ha Hstate". iApply wps_return.
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha"). by iFrame.
  Qed.

  Theorem wp_kind_state api p n :
    fntbl_entry api impl_snakeeyes_unicode_kind -∗ state_byte p n -∗
    WP call_ptr api p {{ r, ⌜val_to_Z r i32 = Some (kind_bits n)⌝ ∗ state_byte p n }}.
  Proof.
    iIntros "Hfn Hstate". iApply (wp_kind_state_from with "[] Hfn Hstate").
    iApply state_access_byte.
  Qed.

  Theorem wp_snakeeyes_unicode_kind api p k :
    fntbl_entry api impl_snakeeyes_unicode_kind -∗ unicode_kind p k -∗
    WP call_ptr api p {{ r, ⌜val_to_Z r i32 = Some k⌝ ∗ unicode_kind p k }}.
  Proof.
    iIntros "Hfn Hkind". iDestruct "Hkind" as (q v n [Hv <-]) "Hbyte".
    iAssert (state_byte p n) with "[Hbyte]" as "Hstate"; first by iExists q, v; iFrame.
    iApply (wp_wand with "[Hfn Hstate]"); first by iApply (wp_kind_state with "Hfn Hstate").
    iIntros (r) "[$ Hstate]". by iApply state_kind.
  Qed.
End Kind.
