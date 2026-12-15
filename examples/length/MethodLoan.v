From SnakeEyes.Runtime Require Import Result Length ContainerSize.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Sequences MethodExamples.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Size.
From SnakeEyes.CPython Require Import SizeDispatch SequenceCheck Payload Container.
From SnakeEyes.Examples.Length Require Import Code Proof Paired PairedDispatch PairedMethod PairedMeasure.

Local Notation limit := (max_int ssize_t).
Local Notation world := (sequence_state nat).
Local Notation success := (Returned 7 : outcome nat).
Local Notation failure := (Raised 5%nat : outcome nat).

Lemma append_success_trace : matching_method success after_method.
Proof.
  destruct (append_before_conversion limit 7) as [Hslot Hclient].
  split; first done. left. by repeat split.
Qed.

Lemma append_failure_trace : matching_method failure before_method.
Proof.
  destruct (append_failed_before_return limit 7) as [Hslot Hclient].
  split; first done. right. by repeat split.
Qed.

Section Slot.
  Context `{!refinedcG Σ}.
  Variable K : world -> option nat -> iProp Σ.
  Variable p : loc.
  Variable path : size_route.
  Variable fn : addr.

  (* Supply the append call for this particular receiver. The
     dispatcher has returned all its fields before control reaches
     append. The continuation can keep writable physical storage. *)
  Definition append_once append :=
    (route_view path p fn -∗
      WP call_pair append p p {{ v,
        (⌜val_to_Z v i32 = Some 0⌝ ∗ K after_method None) ∨
        (⌜val_to_Z v i32 = Some (-1)⌝ ∗ K before_method (Some 5%nat)) }})%I.

  Lemma wp_entry_from_append imports size append :
    route_code path imports size -∗
    fntbl_entry (fn_loc fn) (impl_client_append_box_length append) -∗
    route_view path p fn -∗ append_once append -∗
    WP call_ptr size p {{ v,
      (⌜val_to_Z v ssize_t = Some 7⌝ ∗ K after_method None) ∨
      (⌜val_to_Z v ssize_t = Some (-1)⌝ ∗ K before_method (Some 5%nat)) }}.
  Proof.
    iIntros "Hroute Hfn Hview Happend".
    iApply (wp_routed_size with "Hroute Hview"). iIntros "Hview".
    iApply (wp_client_append_box_length with "Hfn").
    iApply (wp_wand with "(Happend Hview)"). iIntros (v) "[[%Hv HK]|[%Hv HK]]".
    - iLeft. iSplit; first done. iSplit; first by iPureIntro; exists 7. iLeft. by iFrame.
    - iRight. iSplit; first done. iSplit; first by iPureIntro; exists (-1). iRight. by iFrame.
  Qed.

  Theorem wp_slot_from_append client imports size append :
    fntbl_entry client (impl_client_length size) -∗
    route_code path imports size -∗
    fntbl_entry (fn_loc fn) (impl_client_append_box_length append) -∗
    route_view path p fn -∗ append_once append -∗
    WP call_ptr client p {{ v, ∃ out after,
      ⌜matching_method out after ∧ val_to_Z v ssize_t = Some (abi_length out)⌝ ∗
      K after (pending_error out) }}.
  Proof.
    iIntros "Hclient Hroute Hfn Hview Happend".
    iApply (wp_client_length with "Hclient").
    iPoseProof (wp_entry_from_append with "Hroute Hfn Hview Happend") as "H".
    iApply (wp_wand with "H").
    iIntros (v) "[[%Hv HK]|[%Hv HK]]".
    - iExists success, after_method. iFrame. iPureIntro. split; [apply append_success_trace|done].
    - iExists failure, before_method. iFrame. iPureIntro. split; [apply append_failure_trace|done].
  Qed.
End Slot.

Section After.
  Context `{!refinedcG Σ}.
  Variable K R : world -> option nat -> iProp Σ.
  Variable p t : loc.
  Variable flags : Z.
  Local Notation fields := ((object_type p t ∗ type_flags t flags) ∗ var_size p 3)%I.

  (* K need not be recovered after the read. For example, an append
     implementation can give up its write permission and keep a read
     share together with exact array, capacity and reference facts. *)
  Theorem wp_measure_from_append client imports size path fn append env direct :
    feature flags (1 ≪ 25) = true ->
    fntbl_entry client (impl_client_list_size_after_len direct size) -∗
    route_code path imports size -∗
    fntbl_entry (fn_loc fn) (impl_client_append_box_length append) -∗
    payload_helpers env ListItems -∗ fntbl_entry direct (container_body env ListItems) -∗
    route_view path p fn -∗ append_once K p path fn append -∗
    (K after_method None -∗ fields ∗ (fields -∗ R after_method None)) -∗
    (K before_method (Some 5%nat) -∗ R before_method (Some 5%nat)) -∗
    WP call_ptr client p {{ v, ∃ out after,
      ⌜matching_method out after ∧ val_to_Z v ssize_t = Some (abi_length (following_length out))⌝ ∗
      R after (pending_error out) }}.
  Proof.
    iIntros (Hflag) "Hclient Hroute Hfn Hhelpers Hdirect Hview Happend Hread Hfail".
    iApply (wp_client_list_size_after_len (E := nat) with "Hclient").
    iPoseProof (wp_entry_from_append with "Hroute Hfn Hview Happend") as "H".
    iApply (wp_wand with "H").
    iIntros (v) "[[%Hv HK]|[%Hv HK]]".
    - iExists (checked_length limit 5%nat 7). iSplit; first done.
      iDestruct ("Hread" with "HK") as "[Hfields Hclose]".
      iPoseProof (read_specific_list p t flags Hflag env direct 3 with "Hhelpers Hdirect") as "#Hlist".
      iApply ("Hlist" with "Hfields"). iIntros (w Hw) "Hfields".
      iExists success, after_method. iSplit.
      + iPureIntro. split; [apply append_success_trace|done].
      + by iApply "Hclose".
    - iExists (Raised 5%nat). iSplit; first done. iExists failure, before_method.
      iSplit; last by iApply "Hfail". iPureIntro. split; [apply append_failure_trace|done].
  Qed.
End After.
