From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Unary.
From SnakeEyes.CPython Require Import Fields ReserveCells ReserveFields UCS4Widen
  UnicodeDataCode UnicodeInline UnicodeIndirect.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition uin_member (a : loc) :=
  (((UnOp (CastOp PtrOp) PtrOp (!{PtrOp} (Val a))) at{struct_unicode_object} "data")
    at{struct_unicode_storage} "any")%E.

Section Slot.
  Context `{!refinedcG Σ}.

  (* An indirect object retains ownership of this cell even while
     the block it used to point at is being reallocated. *)
  Definition uin_slot p d := (loc_in_bounds p 64 ∗ pointer_word (p +ₗ 56) d)%I.

  Lemma uin_address a p :
    loc_in_bounds p 64 -∗ reads_ptr (pointer_word a p) (uin_member a) (p +ₗ 56).
  Proof.
    iIntros "#Hb". rewrite -any_offset.
    iApply (read_embedded _ _ (unicode_storage p) struct_unicode_storage "any"
      ltac:(by eexists) with "[]").
    - rewrite storage_offset. iApply (loc_in_bounds_offset with "Hb"); first done.
      all: change (ly_size struct_unicode_storage) with 8%nat; simpl; unfold addr; lia.
    - iIntros "!>" (Φ) "[%Ha Ha] Hnext".
      iPoseProof (read_storage a p Ha with "Hb") as "#Hread".
      iApply ("Hread" with "Ha"). iIntros "Ha". by iApply ("Hnext" with "[$Ha]").
  Qed.

  Lemma read_uin_slot a p d :
    ⊢ reads_ptr (pointer_word a p ∗ uin_slot p d) (use{PtrOp} (uin_member a))%E d.
  Proof.
    iIntros "!>" (Φ) "[Ha [#Hb Hd]] Hnext".
    iPoseProof (uin_address a p with "Hb") as "#Haddr".
    iPoseProof (read_word _ _ _ d with "Haddr") as "#Hread".
    iApply ("Hread" with "[$Ha $Hd]"). iIntros "[Ha Hd]".
    by iApply ("Hnext" with "[$Ha $Hb $Hd]").
  Qed.

  Lemma wps_uin_slot a x p d tail Q Ψ :
    pointer_word a p -∗ pointer_word x d -∗ loc_in_bounds p 64 -∗
    (p +ₗ 56) ↦|void*| -∗
    (pointer_word a p -∗ pointer_word x d -∗ uin_slot p d -∗ WPs tail {{ Q, Ψ }}) -∗
    WPs (uin_member a <-{PtrOp} use{PtrOp} (Val x); tail) {{ Q, Ψ }}.
  Proof.
    iIntros "Ha Hx #Hb Hroom Hnext".
    wps_bind. iApply (read_cursor with "Hx"). iIntros "Hx".
    iPoseProof (uin_address a p with "Hb") as "#Haddr".
    set value := val_of_loc d. wps_bind. iApply ("Haddr" with "Ha"). iIntros "Ha".
    iApply (wps_store _ _ _ PtrOp with "Hroom"); first apply val_of_loc_n_length.
    iIntros (Hd) "Hd". by iApply ("Hnext" with "Ha Hx [$Hb $Hd]").
  Qed.
End Slot.
