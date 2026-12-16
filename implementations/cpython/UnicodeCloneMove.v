From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import Fields ReserveCells Payload PayloadCall IntegerCell
  MemCopyModel UnicodeClass UnicodeExtent UnicodeJoinFrame UnicodeJoinProbe UnicodeCloneSpan.
Require SnakeEyes.CPython.UnicodeAppendCode.

Record clone_symbols := CloneSymbols {
  clone_file : loc; clone_data : loc; clone_bad : loc; clone_memcpy : loc; clone_kind : loc
}.

Definition clone_body e f :=
  UnicodeAppendCode.impl__PyUnicode_Copy (clone_file f) (uj_feature e) (clone_data f)
    (uj_length e) (uj_max e) (uj_new e) (uj_type e) (clone_bad f) (clone_memcpy f)
    (clone_kind f).

Definition clone_copy f a b k :=
  Call (Val (clone_memcpy f))
    [size_call_expr (clone_data f) b; size_call_expr (clone_data f) a;
      clone_bytes (clone_kind f) a k].

Section Move.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ).

  (* Keep the source payload fractional. The fresh destination needs
     full access. At size zero both spans still witness valid pointers. *)
  Definition clone_move f p q n c R :=
    (∃ S T src dst u (bytes old : val),
      ⌜(0 ≤ n ≤ allocation_limit c)%Z ∧ length old = length bytes ∧
         length bytes = payload_bytes c n⌝ ∗
      reads_ptr T (call_ptr (clone_data f) q) dst ∗
      reads_ptr S (call_ptr (clone_data f) p) src ∗
      uj_value S (call_ptr (clone_kind f) p) i32 (class_kind c) ∗
      fntbl_entry (clone_memcpy f) memcpy_body ∗
      S ∗ T ∗ src ↦{u} bytes ∗ dst ↦ old ∗
      (S -∗ T -∗ src ↦{u} bytes -∗ dst ↦ bytes -∗ R))%I.

  Lemma wp_clone_move f a b k p q n c R (Φ : val -> iProp Σ) :
    pointer_word a p -∗ pointer_word b q -∗ integer_field k i64 n -∗
    clone_move f p q n c R -∗
    (∀ v, pointer_word a p -∗ pointer_word b q -∗ integer_field k i64 n -∗ R -∗ Φ v) -∗
    WP clone_copy f a b k {{ Φ }}.
  Proof.
    iIntros "Ha Hb Hk Hmove Hnext".
    iDestruct "Hmove" as (S T src dst u bytes old (Hbound & Hsize & Hlen))
      "(Hdst & Hsrc & Hkind & Hcopy & HS & HT & Hbytes & Hold & Hdone)".
    iPoseProof (read_payload_word b with "Hdst") as "#Hto".
    iPoseProof (read_payload_word a with "Hsrc") as "#Hfrom".
    rewrite /clone_copy. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply ("Hto" with "[$Hb $HT]"). iIntros "[Hb HT]".
    iApply ("Hfrom" with "[$Ha $HS]"). iIntros "[Ha HS]".
    iApply (wp_clone_bytes _ _ _ _ _ _ _ _ Hbound with "Hkind Ha Hk HS").
    iIntros (v Hv) "Ha Hk HS". rewrite -Hlen in Hv.
    iPoseProof (wp_memcpy_bytes _ _ _ _ _ _ _ Hsize Hv with "Hcopy Hold Hbytes") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (r) "(_ & Hresult & Hbytes)".
    iApply ("Hnext" with "Ha Hb Hk [HS HT Hbytes Hresult Hdone]"). by iApply ("Hdone" with "HS HT Hbytes Hresult").
  Qed.
End Move.
