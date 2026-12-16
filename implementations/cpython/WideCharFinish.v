From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText Memory.
From SnakeEyes.CAPI Require Import Stack Ssize WideText Memory.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell UnicodeSized
  WideCharFrame WideCharCall WideCharAllocate WideCharProduce WideCharNul.

Local Open Scope string_scope.

Definition wa_report e := text_set (wc_set e) (wc_value e) (wc_embedded e).

Section Finish.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* Discard the allocation before calling into the exception machinery. *)
  Lemma wps_wa_discard e f h p d s Φ :
    Memory.free_api token MemDomain (wc_free e) -∗ wa_counted token f h p d s None -∗
    WP wa_report e {{ _, Φ (val_of_loc NULL_loc) }} -∗
    WPs Goto "#7" {{ wa_blocks e f true, wa_post f true Φ }}.
  Proof.
    iIntros "#Hfree ((Ha & Hb & [%Hx Hx] & Hy) & _ & Howned) Hreport".
    wide_jump. wps_bind. iApply (wp_call_pointer _ _ _ _ Hx with "Hx"). iIntros "Hx".
    iPoseProof (wide_copy_free with "Hfree") as "#Hdrop".
    iApply (wp_wand with "(Hdrop Howned)"). iIntros (v) "_".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    rewrite /AddrOf. wps_bind. iApply (wp_wand with "Hreport"). iIntros (r) "HΦ".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    iDestruct (forget_integer with "Hy") as "Hy".
    iDestruct (forget_word _ d with "[$Hx]") as "Hx"; first done.
    iApply wps_return. by iApply (wa_forget f true h p 0 with "[$Ha $Hb $Hx $Hy] HΦ").
  Qed.

  Definition wa_finish e p d s (old : option val) (Φ : val -> iProp Σ) :=
    (if (negb (present old) && existsb (Z.eqb 0) s)%bool then
      WP wa_report e {{ _, Φ (val_of_loc NULL_loc) }}
    else
      (match old with Some _ => number p (character_count s) | None => ⌜p = NULL_loc⌝ end -∗
       owned (token MemDomain) Wide (val_of_loc d) (terminated s) -∗ Φ (val_of_loc d)))%I.

  (* A supplied size slot suppresses the NUL scan, including for a
     payload with embedded zeros. No-size success requires a full scan. *)
  Lemma wps_wa_finish e f h p d s old Φ :
    valid_text s -> wcslen_spec (wc_strlen e) -∗ Memory.free_api token MemDomain (wc_free e) -∗
    wa_counted token f h p d s old -∗ wa_finish e p d s old Φ -∗
    WPs Goto (if present old then "#5" else "#6") {{ wa_blocks e f true, wa_post f true Φ }}.
  Proof.
    iIntros (Hvalid) "#Hstrlen #Hfree Hbuf Hnext".
    destruct old as [old|]; first by iApply (wps_wa_count with "Hbuf Hnext").
    iApply (wps_wa_embedded _ _ _ _ _ _ _ _ Hvalid with "Hstrlen Hbuf"). iIntros "Hbuf".
    rewrite /wa_finish. destruct (existsb (Z.eqb 0) s).
    - by iApply (wps_wa_discard with "Hfree Hbuf Hnext").
    - iDestruct "Hbuf" as "(Hready & Hslot & Howned)".
      wide_jump. iApply (wps_wa_return with "Hready"). by iApply ("Hnext" with "Hslot Howned").
  Qed.
End Finish.
