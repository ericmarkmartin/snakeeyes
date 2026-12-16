From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import ReserveCells Fields ReferenceTemps UCS4Widen
  UnicodeJoinFrame UnicodeAppendFrame.

Local Open Scope string_scope.

Section Store.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ) (Φ : val -> iProp Σ).

  Definition ua_place pv r R :=
    (pv ↦|void*| ∗ (pointer_word pv r -∗ R))%I.

  Lemma ua_place_from pv old r R :
    pointer_word pv old -∗ (pointer_word pv r -∗ R) -∗ ua_place pv r R.
  Proof. iIntros "Hp $". by iApply forget_word. Qed.

  Lemma wps_ua_place a pv r R tail Q Ψ :
    pointer_word a pv -∗ ua_place pv r R -∗
    (pointer_word a pv -∗ R -∗ WPs tail {{ Q, Ψ }}) -∗
    WPs (!{PtrOp} (Val a) <-{PtrOp} Val r; tail) {{ Q, Ψ }}.
  Proof.
    iIntros "[%Ha Ha] [Hp Hpublish] Hnext". set value := val_of_loc r. wps_bind.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wps_store _ _ _ PtrOp with "Hp"); first apply val_of_loc_n_length.
    iIntros (Hp) "Hp". iApply ("Hnext" with "[$Ha]"); first done.
    by iApply ("Hpublish" with "[$Hp]").
  Qed.

  Definition ua_retain e pv q R :=
    (WP call_ptr (ua_inc e) q {{ v, ⌜v = val_of_loc q⌝ ∗ ua_place pv q R }})%I.

  (* For a left empty singleton CPython releases the previous value,
     retains the right object, then stores that same object in the slot.
     A Unicode subtype on the right keeps its identity. *)
  Definition ua_take e pv p q R :=
    (WP call_ptr (ua_dec e) p {{ _, ua_retain e pv q R }})%I.

  Lemma wps_ua_take e s pv p q Φ :
    ua_side s pv -∗ uj_args (ua_shared s) p q -∗ uj_temps (ua_shared s) -∗
    ua_take e pv p q (Φ VOID) -∗
    WPs Goto "#24" {{ ua_blocks e s, ua_post s Φ }}.
  Proof.
    iIntros "[Hslot Ht] [[%Ha Ha] Hb] Htemps Hcall". uj_jump.
    iApply (wps_release_local _ _ _ _ _ _ _ Ha with "Ha Hcall"). iIntros "Ha Hinc".
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_cursor (uj_right (ua_shared s)) q) as "#Hcursor".
    iApply (read_cast with "Hcursor Hb"). iIntros "Hb".
    iApply (wp_wand with "Hinc"). iIntros (v) "[-> Hplace]".
    iApply (wps_ua_place with "Hslot Hplace"). iIntros "Hslot Hpost".
    iDestruct (forget_word with "Hslot") as "Hslot". iDestruct (forget_word with "Hb") as "Hb".
    iApply wps_return. by iFrame.
  Qed.
End Store.
