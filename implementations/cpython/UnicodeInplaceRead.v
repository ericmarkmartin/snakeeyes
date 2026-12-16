From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import Fields ReserveCells ReserveFields UnicodeDataCode
  UnicodeState UnicodeFlags UnicodeInline UnicodeData UnicodeInplaceSlot.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Read.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ).

  (* Keep the writable cell across the read. The borrowed
     indirect_slot interface forgets its permission fraction. *)
  Theorem wp_uin_data_cell api p d :
    fntbl_entry api impl__PyUnicode_NONCOMPACT_DATA -∗ uin_slot p d -∗
    WP call_ptr api p {{ v, ⌜v = val_of_loc d⌝ ∗ uin_slot p d }}.
  Proof.
    iIntros "#Hfn Hslot".
    iApply (wp_one_local "op" "data" with "Hfn"); [done|done|done|].
    iIntros (a x Ha) "Ha Hx". data_jump. wps_bind.
    iPoseProof (read_uin_slot a p d) as "#Hread".
    iApply ("Hread" with "[$Ha $Hslot]"); first done. iIntros "[Ha Hslot]".
    iApply (wps_store _ _ _ PtrOp with "Hx"); first apply val_of_loc_n_length.
    iIntros (Hx) "Hx". wps_bind. iApply (wp_ptr_local _ _ _ Hx with "Hx"). iIntros "Hx".
    iApply wps_return.
    iPoseProof (forget_word with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hx with "Hx") as "Hx".
    rewrite /local_post. by iFrame.
  Qed.

  Lemma read_uin_data api links p bits d P :
    flag_bit bits 5 = 0 ->
    data_entries api links (IndirectData d) -∗ state_access p bits P -∗
    reads_ptr (uin_slot p d ∗ P) (call_ptr api p) d.
  Proof.
    iIntros (Hcompact) "(#Hfn & #Hflag & #Hdata) #Hstate !>". iIntros (Φ) "[Hslot HP] Hnext".
    iApply (wp_data_dispatch _ _ _ false with "Hfn").
    iPoseProof (wp_snakeeyes_unicode_compact_from with "Hstate Hflag HP") as "Htest".
    iApply (wp_wand with "Htest"). iIntros (v) "[%Hv HP]".
    iSplit; first by iPureIntro; rewrite Hv Hcompact.
    iPoseProof (wp_uin_data_cell with "Hdata Hslot") as "Hget".
    iApply (wp_wand with "Hget"). iIntros (r) "[-> Hslot]".
    by iApply ("Hnext" with "[$Hslot $HP]").
  Qed.
End Read.
