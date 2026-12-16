From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import ReserveCells ReferenceTemps UCS4Widen BytesConcatFrame.

Local Open Scope string_scope.

Section Indirect.
  Context `{!refinedcG Σ}.

  (* Save an indirect lvalue, retaining access to the original slot.
     Py_CLEAR and Py_SETREF share this prefix. *)
  Lemma wps_bc_save t (a pv p : loc) s Q Φ :
    pointer_word a pv -∗ pointer_word pv p -∗ bc_temps t -∗
    (pointer_word a pv -∗ pointer_word pv p -∗
     pointer_word (bc_dst t) pv -∗ pointer_word (bc_old t) p -∗ WPs s {{ Q, Φ }}) -∗
    WPs (Val (bc_dst t) <-{PtrOp} &(!{PtrOp} (Val a));
         Val (bc_old t) <-{PtrOp} use{PtrOp} (!{PtrOp} (Val (bc_dst t)));
         s) {{ Q, Φ }}.
  Proof.
    iIntros "Ha [%Hp Hp] [Hd Ho] Hnext". rewrite /AddrOf. wps_bind.
    iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply (wps_save_ref _ _ _ _ _ _ _ Hp with "Hd Ho Hp"). iIntros (Ho Hd) "Hd Ho Hp".
    by iApply ("Hnext" with "Ha [$Hp] [$Hd] [$Ho]").
  Qed.

  Lemma wps_bc_change t (pv p r : loc) dec (R : iProp Σ) s Q Φ :
    pointer_word pv p -∗ pointer_word (bc_dst t) pv -∗ pointer_word (bc_old t) p -∗
    (pointer_word pv r -∗ WP call_ptr dec p {{ _, R }}) -∗
    (bc_temps t -∗ R -∗ WPs s {{ Q, Φ }}) -∗
    WPs (!{PtrOp} (Val (bc_dst t)) <-{PtrOp} Val r;
         expr: release_local dec (bc_old t);
         s) {{ Q, Φ }}.
  Proof.
    iIntros "[%Hp Hp] [%Hd Hd] [%Ho Ho] Hcall Hnext".
    iApply (wps_replace_ref _ _ _ _ _ _ _ Hd Hp with "Hd Hp"); first apply val_of_loc_n_length.
    iIntros "Hd Hr". iApply (wps_release_local _ _ _ _ _ R _ Ho with "Ho [Hcall Hr]").
    - by iApply ("Hcall" with "[$Hr]").
    - iIntros "Ho HR". by iApply ("Hnext" with "[$Hd $Ho] HR").
  Qed.
End Indirect.
