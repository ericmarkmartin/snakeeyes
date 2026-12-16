From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import ReserveCells UnicodeState UnicodeClass UnicodePayload
  UnicodeRecord UnicodeFlags UnicodeWriteChecks UnicodeDropFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition ud_modes : gmap Z nat := <[0 := 0%nat]> (<[1 := 1%nat]> ∅).
Definition ud_targets := [Goto "#9"; Goto "#10"].

Section State.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ) (Ψ : val -> iProp Σ).

  Lemma wps_ud_state_from e r u f p bits P Ψ :
    flag_bit bits 7 = 0 -> interned_bits bits = 0 ->
    state_access p bits P -∗ pointer_word (ud_arg f) p -∗ P -∗
    (pointer_word (ud_arg f) p -∗ P -∗ WPs Goto "#2" {{ ud_blocks e r u f, Ψ }}) -∗
    WPs Goto "#0" {{ ud_blocks e r u f, Ψ }}.
  Proof.
    iIntros (Hpermanent Hinterned) "#Hstate [%Ha Ha] Hrecord Hnext".
    rewrite /flag_bit in Hpermanent. rewrite /interned_bits in Hinterned.
    ud_jump. wps_bind.
    iApply (wp_state_bits_from _ _ _ 7 1 _ _ Ha with "Hstate Ha Hrecord"); [lia|done|done|].
    iIntros (v Hv) "Ha Hrecord".
    have Hstatic : val_to_Z v i32 = Some 0 by rewrite Hv Hpermanent.
    iApply (wps_if _ _ _ _ _ _ _ 0); first done. ud_jump. ud_jump.
    wps_bind.
    iApply (wp_state_bits_from _ _ _ 0 3 _ _ Ha with "Hstate Ha Hrecord"); [lia|done|done|].
    iIntros (w Hw) "Ha Hrecord".
    have Hmode : val_to_Z w i32 = Some 0 by rewrite Hw Hinterned.
    iApply (wps_switch _ _ _ _ ud_targets (Goto "#11") ud_modes _ Hmode).
    { intros i Hi. vm_compute in Hi. injection Hi as <-. by eexists. }
    ud_jump. by iApply ("Hnext" with "[$Ha] Hrecord").
  Qed.

  (* A fresh compact object's state has neither the permanent bit
     nor either interning bit. This excludes all dictionary calls. *)
  Lemma wps_ud_state e r u f p c n Ψ :
    pointer_word (ud_arg f) p -∗ initialized_record p c n -∗
    (pointer_word (ud_arg f) p -∗ initialized_record p c n -∗
      WPs Goto "#2" {{ ud_blocks e r u f, Ψ }}) -∗
    WPs Goto "#0" {{ ud_blocks e r u f, Ψ }}.
  Proof.
    iIntros "Ha Hrecord Hnext".
    iApply (wps_ud_state_from _ _ _ _ _ (class_state c) _ _ with "[] Ha Hrecord Hnext");
      [by destruct c|by destruct c|iApply state_access_initialized].
  Qed.
End State.
