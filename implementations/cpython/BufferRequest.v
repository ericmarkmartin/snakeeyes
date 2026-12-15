From Stdlib Require Import Strings.Ascii Strings.String.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects BufferAccess.
From SnakeEyes.CAPI Require Import Branch Stack BufferLayout CString Errors.
From SnakeEyes.CPython Require Import Probe SequenceCheck.

Local Open Scope string_scope.

Definition abstract_bytes (s : string) : list Z :=
  (λ c, Z.of_N (Ascii.N_of_ascii c)) <$> String.list_ascii_of_string s.

Definition flag_is (a : loc) n :=
  BinOp (EqOp i32) (IntOp i32) (IntOp i32) (use{IntOp i32} (Val a))%E (i2v n i32).

Definition wrong_request a :=
  LogicalOr (IntOp i32) (IntOp i32) i32 (flag_is a 256) (flag_is a 512).

Section Request.
  Context `{!refinedcG Σ}.

  Lemma read_flag_eq a v flags n :
    has_layout_loc a (it_layout i32) -> int_value v flags -> val_to_Z (i2v n i32) i32 = Some n ->
    ⊢ reads_flag (a ↦ v) (flag_is a n) (Z.eqb flags n).
  Proof.
    iIntros (Ha Hv Hn) "!>". iIntros (Φ) "Ha HΦ". iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
    iApply (wp_int_eq _ _ _ flags n); [done|done|]. iNext.
    have Heq : bool_decide (flags = n) = Z.eqb flags n.
    { case_bool_decide; symmetry; [by apply Z.eqb_eq|by apply Z.eqb_neq]. }
    rewrite Heq. iApply ("HΦ" with "[] Ha"). by rewrite i2v_bool_Some.
  Qed.

  Lemma read_bad_flags a v flags :
    has_layout_loc a (it_layout i32) -> int_value v flags ->
    ⊢ reads_flag (a ↦ v) (wrong_request a) (bad_flags flags).
  Proof.
    intros Ha Hv. iApply flag_or; by iApply (read_flag_eq _ _ _ _ Ha Hv).
  Qed.

  Lemma wps_nonzero blocks Φ a v flags join yes no :
    has_layout_loc a (it_layout i32) -> int_value v flags ->
    a ↦ v -∗ (a ↦ v -∗ WPs Goto (if bool_decide (flags <> 0%Z) then yes else no)
      {{ blocks, Φ }}) -∗
    WPs (if{IntOp i32, join}: (use{IntOp i32} (Val a)) !={IntOp i32, IntOp i32, i32} (i2v 0 i32)
      then Goto yes else Goto no) {{ blocks, Φ }}.
  Proof.
    iIntros (Ha Hv) "Ha Hnext". wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
    iApply (wp_int_ne _ _ _ flags 0); [done|done|]. iNext.
    iApply (wps_if _ _ _ _ _ _ _ _ (i2v_bool_Some _ _)).
    destruct (bool_decide (flags <> 0%Z)); by iApply ("Hnext" with "Ha").
  Qed.

  Context {W E : Type}.
  Variable runtime : W -> option E -> iProp Σ.

  Definition bad_request_spec (fail : W -> E -> W -> Prop) (api filename : loc) line : iProp Σ :=
    (□ ∀ w, runtime w None -∗
       cstring filename (abstract_bytes "Objects/abstract.c") ∗
       (cstring filename (abstract_bytes "Objects/abstract.c") -∗
         WP Call (Val api) [Val filename; Val (i2v line i32)] {{ _, raised_post runtime (fail w) }}))%I.

  Lemma wps_raise_status blocks Φ e (fail : E -> W -> Prop) :
    WP e {{ _, raised_post runtime fail }} -∗
    (∀ err after, ⌜fail err after⌝ -∗ runtime after (Some err) -∗ Φ (i2v (-1) i32)) -∗
    WPs (expr: e; Return (UnOp NegOp (IntOp i32) (i2v 1 i32))) {{ blocks, Φ }}.
  Proof.
    iIntros "Hcall HΦ". wps_bind. iApply (wp_wand with "Hcall").
    iIntros (v) "H". iDestruct "H" as (err after Hfail) "Hw".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext. wps_bind.
    iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
    iApply wps_return. by iApply ("HΦ" with "[] Hw").
  Qed.

  Lemma wps_bad_request blocks Φ (fail : W -> E -> W -> Prop) api filename line w :
    bad_request_spec fail api filename line -∗ runtime w None -∗
    (∀ err after, ⌜fail w err after⌝ -∗ runtime after (Some err) -∗ Φ (i2v (-1) i32)) -∗
    WPs (expr: Call (Val api) [AddrOf (Val filename); Val (i2v line i32)];
      Return (UnOp NegOp (IntOp i32) (i2v 1 i32))) {{ blocks, Φ }}.
  Proof.
    iIntros "#Hbad Hw HΦ". iDestruct ("Hbad" with "Hw") as "[Hfile Hcall]".
    by iApply (wps_raise_status with "(Hcall Hfile) HΦ").
  Qed.
End Request.
