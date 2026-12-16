From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Stack Branch Memory.
From SnakeEyes.CPython Require Import BufferMethods Thread Fields ReferenceWrappers ReserveCells IntegerCell UnicodeInline UnicodeAllocation
  UTF8ViewEnsure UTF8FillCode UTF8FillFrame UTF8FillBuffer UTF8FillStart UTF8FillAllocate
  UTF8FillCopy UTF8FillInstall UTF8FillResult UTF8FillFinish.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Ready.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (P : Z -> iProp Σ).

  (* The end cursor is read once to get the allocation size. A single
     additional byte is enough for the terminating zero. *)
  Lemma wps_writer_ready e f h path bytes P :
    Z.of_nat (length bytes) < max_int i64 ->
    fill_services token e -∗ pointer_word (ff_string f) h -∗ fill_header_space f -∗
    pointer_word (ff_end f) (writer_end (ff_writer f) path bytes) -∗
    fill_start_space f -∗ writer_ready token e h (ff_writer f) path bytes P -∗
    WPs Goto "#2" {{ fill_blocks e f, fill_post f (view_status P) }}.
  Proof.
    iIntros (Hn) "(Hbytes & Hmalloc & Hcopy & Hset) Ha Hheader Hend (Hc & Hs & Hl)
      (Hcache & [Hfields Hdata] & Hdrop)".
    data_jump. rewrite /AddrOf. wps_bind.
    iApply (wp_writer_view with "Hbytes Hfields"). iIntros "Hfields".
    iApply (wps_store _ _ _ PtrOp with "Hs"); first apply val_of_loc_n_length.
    iIntros (Hs) "Hs". wps_bind.
    iApply (wp_writer_length _ _ (ff_writer f) path bytes _ Hn with
      "Hend [$Hs] [$Hfields $Hdata]"); first done.
    iIntros (v Hv) "Hend Hstart Hpayload".
    iDestruct (forget_word with "Hend") as "Hend".
    iApply (wps_set_integer _ _ _ _ _ _ _ Hv with "Hl"). iIntros "Hlen".
    wps_bind. iApply (wp_cache_allocate _ _ _ _ _ Hn with "Hmalloc Hlen").
    iIntros (r) "Hlen Hspace".
    iApply (wps_unicode_space with "Hc Hspace"). iSplit.
    - iIntros "Hc _". iDestruct (forget_word with "Ha") as "Ha".
      iDestruct (forget_word with "Hstart") as "Hs".
      iDestruct (forget_integer with "Hlen") as "Hl".
      by iApply (wps_cache_failed token _ _ h path bytes with
        "Ha Hheader Hend [$Hc $Hs $Hl] [$Hcache $Hpayload $Hdrop]").
    - iIntros (k [_ Hk]) "Hk Hroom". data_jump.
      iApply (wps_cache_success token _ _ _ k path bytes with
        "Hcopy Hset Ha Hheader Hend [$Hk $Hstart $Hlen] Hroom [$Hcache $Hpayload $Hdrop]").
      done.
  Qed.

  Lemma wps_fill_output e f h v P :
    fill_services token e -∗ pointer_word (ff_string f) h -∗ fill_header_space f -∗
    ff_end f ↦|void*| -∗ fill_start_space f -∗
    encoded_output token e h (ff_writer f) P v -∗
    WPs (Val (ff_end f) <-{PtrOp} Val v; Goto "#1")
      {{ fill_blocks e f, fill_post f (view_status P) }}.
  Proof.
    iIntros "Hservices Ha Hheader Hend Hstart Hout".
    iDestruct "Hout" as "[[%Hv Hdrop]|(%finish & [%Hv %Hnz] & Hpre & %path & %bytes & %Hsize & Hready)]".
    - iApply (wps_store _ _ _ PtrOp with "Hend"); first exact (val_to_loc_length _ (ex_intro _ _ Hv)).
      iIntros (Hr) "Hend". data_jump. wps_bind. iApply wp_left_operand.
      iApply (wp_reference_load _ _ _ _ Hr Hv with "Hend"). iIntros "Hend".
      iApply (wp_is_null _ _ Hv). iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iDestruct (forget_word with "Ha") as "Ha".
      iDestruct (forget_reference _ _ _ Hr Hv with "Hend") as "Hend".
      by iApply (wps_encoder_failed with "Ha Hheader Hend Hstart Hdrop").
    - subst v. destruct Hsize as [-> Hn].
      iApply (wps_store _ _ _ PtrOp with "Hend"); first apply val_of_loc_n_length.
      iIntros (Hr) "Hend". data_jump. wps_bind. iApply wp_left_operand.
      iApply (wp_ptr_local _ _ _ Hr with "Hend"). iIntros "Hend".
      iApply (wp_pointer_null with "Hpre").
      rewrite (bool_decide_false _ Hnz).
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. data_jump.
      by iApply (wps_writer_ready _ _ _ _ _ _ Hn with
        "Hservices Ha Hheader [$Hend] Hstart Hready").
  Qed.
End Ready.
