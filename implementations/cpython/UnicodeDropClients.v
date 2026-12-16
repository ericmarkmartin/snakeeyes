From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Binary Indexed Forward.
From SnakeEyes.CPython Require Import Increment SharedCount NoMemoryGuard GCTrackFrame ReserveState
  UnicodeAppendConsume UnicodeDropAppend.
From SnakeEyes.Examples.StringMutation Require Import Code AppendCopy.

Local Open Scope Z_scope.

Section Clients.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable oom : oom_env.
  Variable gc : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation ready := (ud_ready token oom gc d t interp cls mt).
  Local Notation result := (ud_result token oom gc d t interp cls mt).

  Theorem wp_client_append_private client api pv p new r flags c a q y b w :
    fntbl_entry client (impl_client_append api) -∗
    ready api pv p new r flags c a q y b w -∗
    WP call_pair client pv q {{ _, result pv new r flags c a q y b w }}.
  Proof.
    iIntros "Hclient Hready".
    iApply (wp_forward_void [("receiver", PtrOp); ("value", PtrOp)] client api
      [val_of_loc pv; val_of_loc q] with "Hclient"); [check_forwarder|check_arguments|].
    by iApply (wp_ud_append with "Hready").
  Qed.

  Theorem wp_client_append_del_private client wrapper api dealloc pv p new r flags c a q y b w m :
    1 < m -> fntbl_entry client (impl_client_append_del wrapper) -∗
    ua_consume_code wrapper api dealloc -∗ count_words q m -∗
    ready api pv p new r flags c a q y b w -∗
    WP call_pair client pv q {{ _,
      result pv new r flags c a q y b w ∗ count_words q (shared_step m) }}.
  Proof.
    iIntros (Hm) "Hclient Hcode Hwords Hready".
    iApply (wp_forward_void [("receiver", PtrOp); ("value", PtrOp)] client wrapper
      [val_of_loc pv; val_of_loc q] with "Hclient"); [check_forwarder|check_arguments|].
    iApply (wp_ua_consume_shared _ _ _ _ _ _ _ Hm with "Hcode Hwords").
    by iApply (wp_ud_append with "Hready").
  Qed.

  (* Py_NewRef followed by a decrement restores a mortal count below
     the sign transition. shared_after_retain also covers immortality. *)
  Theorem wp_client_append_copy_private client wrapper api dealloc retain pv p new r flags c a q y b w m :
    0 < m -> fntbl_entry client (impl_client_append_copy wrapper retain) -∗
    ua_new_code retain -∗ ua_consume_code wrapper api dealloc -∗ count_words q m -∗
    ready api pv p new r flags c a q y b w -∗
    WP call_pair client pv q {{ _,
      result pv new r flags c a q y b w ∗ count_words q (shared_step (incremented m)) }}.
  Proof.
    iIntros (Hm) "Hclient Hnew Hcode Hwords Hready".
    iApply (wp_append_copy_body with "Hclient").
    iPoseProof (wp_ua_newref with "Hnew Hwords") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[-> Hwords]".
    iApply (wp_ua_consume_shared _ _ _ _ _ _ _ (increased_shared m Hm) with "Hcode Hwords").
    by iApply (wp_ud_append with "Hready").
  Qed.

End Clients.
