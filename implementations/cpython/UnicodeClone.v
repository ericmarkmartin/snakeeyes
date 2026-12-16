From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack TwoArgs.
From SnakeEyes.CPython Require Import Probe ReserveCells Payload IntegerCell SingleFrame
  UCS4Widen UCS4Allocate UnicodeMaximum UnicodeJoinFrame UnicodeJoinGuard UnicodeJoinProbe
  UnicodeJoinAllocate UnicodeCloneMove.

Local Open Scope string_scope.

Definition clone_blocks e f a b k :=
  single_blocks (clone_body e f) "unicode" a [b; k].

Section Copy.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition clone_work e f p Φ :=
    (∃ P n c R K,
      reads_size P (call_ptr (uj_length e) p) n ∗
      uj_value P (call_ptr (uj_max e) p) u32 (class_limit c) ∗ P ∗
      uj_allocate (uj_new e) n c R K ∗
      ((P -∗ R -∗ Φ (val_of_loc NULL_loc)) ∧
       (∀ q, P -∗ K q -∗ clone_move f p q n c (Φ (val_of_loc q)))))%I.

  Definition clone_post a b k Φ v :=
    (a ↦|void*| ∗ b ↦|void*| ∗ k ↦|it_layout i64| ∗ Φ v)%I.

  Lemma wps_clone_work e f a b k p Φ :
    pointer_word a p -∗ b ↦|void*| -∗ k ↦|it_layout i64| -∗
    clone_work e f p Φ -∗
    WPs Goto "#1" {{ clone_blocks e f a b k, clone_post a b k Φ }}.
  Proof.
    iIntros "Ha Hb Hk (%P & %n & %c & %R & %K & Hlen & Hmax & HP & Hmake & Hnext)".
    uj_jump. iApply (wps_uj_save with "Hlen Ha HP Hk"). iIntros "Ha HP Hk".
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_read_integer with "Hk"). iIntros (v Hv) "Hk".
    iPoseProof (read_uj_value _ _ a with "Hmax") as "#Hget".
    iApply ("Hget" with "[$Ha $HP]"). iIntros (u Hu) "[Ha HP]".
    iSpecialize ("Hmake" $! v u with "[] []"); [done|done|].
    iApply (wp_wand with "Hmake"). iIntros (z) "Hspace".
    iApply (wps_unicode_space_left with "Hb Hspace"). iSplit.
    - iDestruct "Hnext" as "[Hfail _]". iIntros "Hb HR". uj_jump.
      iApply wps_return. iDestruct (forget_word with "Ha") as "Ha".
      iDestruct (forget_integer with "Hk") as "Hk". iFrame. by iApply ("Hfail" with "HP HR").
    - iDestruct "Hnext" as "[_ Hok]". iIntros (q) "Hb HK".
      iSpecialize ("Hok" with "HP HK"). uj_jump. uj_jump. wps_bind.
      iApply (wp_clone_move with "Ha Hb Hk Hok"). iIntros (r) "Ha Hb Hk Hout".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      wps_bind. iApply (read_cursor with "Hb"). iIntros "Hb". iApply wps_return.
      iDestruct (forget_word with "Ha") as "Ha". iDestruct (forget_word with "Hb") as "Hb".
      iDestruct (forget_integer with "Hk") as "Hk". by iFrame.
  Qed.

  (* _PyUnicode_Copy repeats the feature test even when its caller
     PyUnicode_FromObject has already proved the subtype branch. *)
  Theorem wp__PyUnicode_Copy api e f p P (ok : bool) Φ :
    fntbl_entry api (clone_body e f) -∗ uj_check e p P ok -∗ P -∗
    (P -∗ if ok then clone_work e f p Φ
          else WP Call (Val (clone_bad f)) [Val (clone_file f); Val (i2v 2419 i32)]
            {{ _, Φ (val_of_loc NULL_loc) }}) -∗
    WP call_ptr api p {{ Φ }}.
  Proof.
    iIntros "Hfn #Htest HP Hnext".
    iApply (wp_single_frame _ "unicode" with "Hfn"); [done|done|].
    iIntros (a locals Ha) "Ha Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|b [|k [|? ?]]]; try discriminate.
    iDestruct "Hlocals" as "(Hb & Hk & _)".
    uj_jump. wps_bind. iApply ("Htest" $! a with "[$Ha $HP]"); first done.
    iIntros (v Hv) "[Ha HP]". iSpecialize ("Hnext" with "HP").
    iApply wps_if; first exact Hv. destruct ok.
    - uj_jump. iPoseProof (wps_clone_work with "Ha Hb Hk Hnext") as "Hrun".
      iApply (wps_wand with "Hrun"). iIntros (r) "(Ha & Hb & Hk & Hout)".
      rewrite /single_post /indexed_locals /=. by iFrame.
    - uj_jump. wps_bind. iApply (wp_wand with "Hnext"). iIntros (r) "Hout".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext. iApply wps_return.
      iDestruct (forget_word with "Ha") as "Ha". rewrite /single_post /indexed_locals /=. by iFrame.
  Qed.
End Copy.
