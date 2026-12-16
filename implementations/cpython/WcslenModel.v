From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import Unary Stack Branch WideText.
From SnakeEyes.CPython Require Import IntegerCell ReserveCells MemCopyModel UnicodeUnit UCS4Room UCS4Input
  UCS4Widen UCS4Step.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Fixpoint wide_prefix (s : text) : Z :=
  match s with
  | [] => 0
  | c :: rest => if 0 =? c then 0 else 1 + wide_prefix rest
  end.

Lemma wide_prefix_full s :
  (wide_prefix s = character_count s) <-> existsb (Z.eqb 0) s = false.
Proof.
  induction s as [|c s IH]; first done.
  change ((if 0 =? c then 0 else 1 + wide_prefix s) = Z.of_nat (S (length s)) <->
    ((0 =? c) || existsb (Z.eqb 0) s)%bool = false).
  rewrite Nat2Z.inj_succ. destruct (0 =? c); simpl.
  - split; [lia|discriminate].
  - rewrite -IH /character_count. lia.
Qed.

(* A separate model of the C library routine. The cursor always points
   to an initialized wchar_t and stops at the first zero. *)
Definition wcslen_body : function := {|
  f_args := [("p", void*)];
  f_local_vars := [("i", it_layout u64)];
  f_init := "init";
  f_code := (
    <[ "init" := "i" <-{IntOp u64} (i2v 0 u64); Goto "test" ]> $
    <[ "test" := if{IntOp i32, None}: use{IntOp i32} (!{PtrOp} "p")
      then Goto "more" else Goto "done" ]> $
    <[ "more" :=
      "p" <-{PtrOp} ((!{PtrOp} "p") at_offset{it_layout i32,PtrOp,IntOp i32} (i2v 1 i32));
      "i" <-{IntOp u64} (use{IntOp u64} "i") +{IntOp u64,IntOp u64} (i2v 1 u64);
      Goto "test" ]> $
    <[ "done" := Return (use{IntOp u64} "i") ]> $∅)%E
|}.

Definition wcslen_blocks (a k : loc) :=
  subst_stmt [("p", val_of_loc a); ("i", val_of_loc k)] <$> f_code wcslen_body.

Section Scan.
  Context `{!refinedcG Σ}.

  Lemma wps_wcs_probe a k p q c Φ :
    has_layout_loc p (it_layout i32) -> c ∈ i32 ->
    pointer_word a p -∗ p ↦{q} i2v c i32 -∗
    (pointer_word a p -∗ p ↦{q} i2v c i32 -∗
      WPs Goto (if 0 =? c then "done" else "more") {{ wcslen_blocks a k, Φ }}) -∗
    WPs Goto "test" {{ wcslen_blocks a k, Φ }}.
  Proof.
    iIntros (Hp Hc) "Ha Hc Hnext". copy_jump. wps_bind. wp_bind.
    iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply (wp_deref with "Hc"); [by right|apply val_to_of_loc|done|exact (i2v_length _ _)|].
    have Hv := val_to_of_Z _ _ _ _ (unit_encoded _ _ Hc).
    iNext. iIntros (st) "Hc". rewrite (mem_cast_id_int _ _ _ Hv).
    iApply (wps_if _ _ _ _ _ _ _ _ Hv). destruct c; by iApply ("Hnext" with "Ha Hc").
  Qed.

  Lemma wps_wcs_step a k p i Φ :
    i + 1 ∈ u64 -> loc_in_bounds (ucs_advance p 1) 0 -∗
    pointer_word a p -∗ integer_field k u64 i -∗
    (pointer_word a (ucs_advance p 1) -∗ integer_field k u64 (i+1) -∗
      WPs Goto "test" {{ wcslen_blocks a k, Φ }}) -∗
    WPs Goto "more" {{ wcslen_blocks a k, Φ }}.
  Proof.
    iIntros (Hinc) "#Hb Ha (%Hk & %v & %Hv & Hk) Hnext". copy_jump.
    iApply (wps_ucs_move _ _ LongWidth 1 _ _ _ ltac:(done) with "Hb Ha"). iIntros "Ha".
    iApply (wps_copy_increment _ _ _ _ _ _ Hk Hv Hinc with "Hk"). iIntros (u Hu) "Hk".
    iApply ("Hnext" with "Ha [Hk]"). iSplit; first done. iExists u. by iFrame.
  Qed.

  Lemma wps_wcs_done a k p i Φ :
    pointer_word a p -∗ integer_field k u64 i -∗
    (∀ v, ⌜val_to_Z v u64 = Some i⌝ -∗ a ↦|void*| -∗ k ↦|it_layout u64| -∗ Φ v) -∗
    WPs Goto "done" {{ wcslen_blocks a k, Φ }}.
  Proof.
    iIntros "Ha Hk Hnext". copy_jump. wps_bind. iApply (wp_read_integer with "Hk").
    iIntros (v Hv) "Hk". iApply wps_return.
    iApply ("Hnext" with "[//] [Ha] [Hk]").
    - by iApply (forget_word with "Ha").
    - by iApply (forget_integer with "Hk").
  Qed.
End Scan.
