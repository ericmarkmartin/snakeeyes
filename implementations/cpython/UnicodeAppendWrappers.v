From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Binary Indexed Forward.
From SnakeEyes.CPython Require Import Increment SharedCount NoMemoryGuard GCTrackFrame ReserveState
  UnicodeAppendConsume UnicodeAppendText.
From SnakeEyes.Examples.StringMutation Require Import Code AppendCopy.

Local Open Scope Z_scope.

Section Clients.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable oom : oom_env.
  Variable gc : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation storage := (ua_text_storage token oom gc d t interp cls mt).
  Local Notation ready := (ua_text_ready token oom gc d t interp cls mt).
  Local Notation result := (ua_text_result token oom gc d t interp cls mt).

  Theorem wp_client_append_del_text client wrapper api dealloc rt pv p q flags x y a b n m new refs w :
    1 < m -> fntbl_entry client (impl_client_append_del wrapper) -∗
    ua_consume_code wrapper api dealloc -∗ count_words q m -∗
    ready api rt pv p q flags x y a b n new refs w -∗
    WP call_pair client pv q {{ _,
      result pv new rt flags refs p q x y a b n w ∗ count_words q (shared_step m) }}.
  Proof.
    iIntros (Hm) "Hclient Hcode Hwords Hready".
    iApply (wp_forward_void [("receiver", PtrOp); ("value", PtrOp)] client wrapper
      [val_of_loc pv; val_of_loc q] with "Hclient"); [check_forwarder|check_arguments|].
    iApply (wp_ua_consume_shared _ _ _ _ _ _ _ Hm with "Hcode Hwords").
    by iApply (wp_ua_text with "Hready").
  Qed.

  (* Py_NewRef followed by a decrement restores a mortal count below
     the sign transition. shared_after_retain also covers immortality. *)
  Theorem wp_client_append_copy_text client wrapper api dealloc retain rt pv p q flags
      x y a b n m new refs w :
    0 < m -> fntbl_entry client (impl_client_append_copy wrapper retain) -∗
    ua_new_code retain -∗ ua_consume_code wrapper api dealloc -∗ count_words q m -∗
    ready api rt pv p q flags x y a b n new refs w -∗
    WP call_pair client pv q {{ _,
      result pv new rt flags refs p q x y a b n w ∗ count_words q (shared_step (incremented m)) }}.
  Proof.
    iIntros (Hm) "Hclient Hnew Hcode Hwords Hready".
    iApply (wp_append_copy_body with "Hclient").
    iPoseProof (wp_ua_newref with "Hnew Hwords") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[-> Hwords]".
    iApply (wp_ua_consume_shared _ _ _ _ _ _ _ (increased_shared m Hm) with "Hcode Hwords").
    by iApply (wp_ua_text with "Hready").
  Qed.

  (* On an aliased input the first retain contributes to the shared
     count read by unicode_modifiable. Even a last-owner destructor
     for the consuming release can use the new slot and exception. *)
  Theorem wp_client_append_copy_alias client wrapper api dealloc retain rt pv p flags
      x y a b m new refs w (Q : iProp Σ) :
    0 < m -> fntbl_entry client (impl_client_append_copy wrapper retain) -∗
    ua_new_code retain -∗ ua_consume_code wrapper api dealloc -∗ count_words p m -∗
    storage api rt pv p p flags x y a b (incremented m) new refs w -∗
    (result pv new rt flags refs p p x y a b (incremented m) w -∗
       Release.can_release dealloc p Q) -∗
    WP call_pair client pv p {{ _, Q }}.
  Proof.
    iIntros (Hm) "Hclient Hnew Hcode Hwords Hready Hdrop".
    iApply (wp_append_copy_body with "Hclient").
    iPoseProof (wp_ua_newref with "Hnew Hwords") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[-> Hwords]".
    iApply (wp_ua_consume with "Hcode").
    iPoseProof (wp_ua_text with "[$Hwords $Hready]") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v') "Hresult". by iApply "Hdrop".
  Qed.

  Corollary wp_client_append_copy_shared client wrapper api dealloc retain rt pv p flags
      x y a b m new refs w :
    1 < m -> fntbl_entry client (impl_client_append_copy wrapper retain) -∗
    ua_new_code retain -∗ ua_consume_code wrapper api dealloc -∗ count_words p m -∗
    storage api rt pv p p flags x y a b (incremented m) new refs w -∗
    WP call_pair client pv p {{ _,
      result pv new rt flags refs p p x y a b (shared_step (incremented m)) w }}.
  Proof.
    iIntros (Hm) "Hclient Hnew Hcode Hwords Hready".
    iApply (wp_client_append_copy_alias _ _ _ _ _ _ _ _ _ _ _ _ _ m _ _ _ _ ltac:(lia)
      with "Hclient Hnew Hcode Hwords Hready").
    iIntros "(Htypes & Hsrc & Hwords & Hout)".
    have Hlive : 1 < shared_step (incremented m).
    { rewrite shared_after_retain. case_decide; first done. apply increased_shared. lia. }
    iPoseProof (can_release_shared dealloc _ _ Hlive with "Hwords") as "Hdrop".
    iApply (can_release_mono with "Hdrop"). iIntros "Hwords". by iFrame.
  Qed.
End Clients.
