From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.Iris Require Import Contract Quiet StreamWrite.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import ReferenceWrappers SequenceCheck ReleaseCode
  SysFormatCode SysFormatBinding SysFormatFrame SysFile SysFallback SysCleanup.
Local Open Scope string_scope.

Section Route.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable ptr : O -> loc.
  Variable e : stream_symbols.

  Definition file_code :=
    (fntbl_entry (stream_helper e) (send_body e) ∗
     loc_in_bounds (stream_runtime e) (ly_size struct_runtime) ∗
     fntbl_entry (stream_xdec e) (impl_Py_XDECREF (stream_dec e)) ∗
     physical runtime owned ptr)%I.

  Definition failed t fp msg (Q : iProp Σ) :=
    run (reset e t) tt (λ _, run (recover (cache ptr e) (raw e fp)) msg
      (λ _ : api_result unit E, Q)).

  Definition after_write t fp msg Q (out : api_result unit E) :=
    match out with Returned _ => Q | Raised _ => failed t fp msg Q end.
  Definition attempt t fp msg (out : api_result O E) Q :=
    match out with
    | Returned file => run (transmit (write runtime owned ptr e) (drop ptr e) file)
        msg (after_write t fp msg Q)
    | Raised _ => failed t fp msg Q
    end.

  (* A null file skips the Python call. It still goes through the C
     helper, which returns the same status used for a failed method. *)
  Lemma wp_attempt t fp msg out v Q :
    file_code -∗ object_value ptr out v -∗ attempt t fp msg out Q -∗
    WP Call (Val (stream_helper e)) [Val (ptr msg); Val v] {{ r,
      file_live ptr (value out) ∗
      ((⌜r = i2v 0 i32⌝ ∗ Q) ∨ (⌜r = i2v (-1) i32⌝ ∗ failed t fp msg Q)) }}.
  Proof.
    iIntros "(#Hfn & #Hr & _ & #Hphys) Hv H".
    destruct out as [file|err].
    - iDestruct "Hv" as "[%Hv #Hb]". destruct Hv as [-> Hnz].
      iPoseProof (wp_sys_pyfile_write_unicode runtime owned ptr e file msg
        (after_write t fp msg Q) with "Hfn Hr Hphys Hb H") as "H".
      iApply (wp_wand with "H"). iIntros (r) "H". iDestruct "H" as ([[]|err] ->) "H".
      + iSplitR; first by iSplit. iLeft. by iFrame.
      + iSplitR; first by iSplit. iRight. by iFrame.
    - iDestruct "Hv" as %Hv. iApply (wp_missing_file _ _ _ _ Hv with "Hfn").
      iSplit; first done. iRight. by iFrame.
  Qed.

  Lemma file_location out v :
    object_value ptr (E:=E) out v -∗
    ⌜val_to_loc v = Some (file_address ptr (value out))⌝.
  Proof.
    destruct out as [x|err]; last by iIntros "$".
    iIntros "[%Hv _]". destruct Hv as [-> _]. iPureIntro. apply val_to_of_loc.
  Qed.

  (* The message and stream stay live across the method and any
     fallback. Only the stream lookup itself runs with no file root. *)
  Lemma wps_route f t key fp msg Q Ψ :
    file_code -∗ slot (sf_key f) key -∗ sf_file f ↦|void*| -∗
    route_slots ptr f t fp msg -∗
    run (deliver runtime owned ptr e t key fp) msg (λ _, run (drop ptr e) msg (λ _, Q)) -∗
    (Q -∗ slot (sf_thread f) t -∗ cleared f -∗ WPs Goto "#1" {{ stream_blocks e f, Ψ }}) -∗
    WPs Goto "#2" {{ stream_blocks e f, Ψ }}.
  Proof.
    iIntros "#Hcode [%Hkey Hkey] Hfile (Ht & Hfp & [%Hm Hm] & Hu) Hlookup Hnext".
    iDestruct "Hcode" as "(#Hfn & #Hr & #Hx & #Hphys)".
    stream_jump. wps_bind.
    iApply (wp_call_pointer _ _ _ _ Hkey with "Hkey"). iIntros "Hkey".
    iPoseProof (forget_pointer _ _ Hkey with "Hkey") as "Hkey".
    iApply (wp_wand with "Hlookup"). iIntros (v) "H".
    iDestruct (inspect_result with "Hphys H") as (out) "[Hv H]".
    iDestruct (file_location with "Hv") as %Hv.
    iApply (wps_store _ _ _ PtrOp with "Hfile"); first exact (val_to_loc_length v (ex_intro _ _ Hv)).
    iIntros (Hfile) "Hfile". wps_bind. iApply wp_left_operand.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Hm with "Hm"). iIntros "Hm".
    iApply (wp_reference_load _ _ _ _ Hfile Hv with "Hfile"). iIntros "Hfile".
    set release := drop_file ptr e (value out) (run (drop ptr e) msg (λ _, Q)).
    iPoseProof (wp_attempt t fp msg out v release
      with "[$Hfn $Hr $Hx $Hphys] Hv [H]") as "Hsend".
    { destruct out; iExact "H". }
    iApply (wp_wand with "Hsend"). iIntros (r) "[Hlive Hstatus]".
    iAssert (route_slots ptr f t fp msg) with "[Ht Hfp Hm Hu]" as "Hslots".
    { iFrame "Ht Hfp Hu". by iFrame. }
    iAssert (release -∗ route_slots ptr f t fp msg -∗
      WPs Goto "#3" {{ stream_blocks e f, Ψ }})%I
      with "[Hkey Hfile Hlive Hnext]" as "Hdone".
    { iIntros "Hdrop Hslots".
      iApply (wps_cleanup ptr e f t fp msg (value out) v Q Ψ
        with "Hx Hslots Hkey [Hfile] Hlive Hdrop Hnext"). by iFrame. }
    iDestruct "Hstatus" as "[[-> H]|[-> H]]".
    - iApply (wp_int_ne _ _ _ 0 0); [done|done|]. iNext.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. stream_jump.
      by iApply ("Hdone" with "H Hslots").
    - iApply (wp_int_ne _ _ _ (-1) 0); [done|done|]. iNext.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iApply (wps_fallback ptr e f t fp msg (λ _ : api_result unit E, release)
        with "Hslots H"). iIntros (_) "H Hslots". by iApply ("Hdone" with "H Hslots").
  Qed.
End Route.
