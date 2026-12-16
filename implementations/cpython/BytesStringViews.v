From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory StringBuffers.
From SnakeEyes.CAPI Require Import Unary Ternary Forward StringBuffers.
From SnakeEyes.CPython Require Import SequenceCheck BytesNewFrame ObjectRelease BytePrefix
  BytesViewFrame BytesViewGuard BytesViewValid BytesViewApi BytesViewRow BytesViewLoaded
  BytesViewRelease.
From SnakeEyes.Examples.StringBuffers Require Import Code Copy.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma bytes_nul_clean bs : byte0 ∉ bs -> bytes_nul bs = false.
Proof.
  intros Hclean. rewrite /bytes_nul. apply Bool.not_true_is_false.
  rewrite existsb_exists. intros (x & Hin & Hzero). apply Z.eqb_eq in Hzero.
  apply List.in_map_iff in Hin as (b & <- & Hb). rewrite -list_elem_of_In in Hb.
  apply Hclean. have -> : byte0 = b by apply byte_eq. done.
Qed.

Section Views.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition bytes_string_readers d e r get ptr check view drop :=
    (fntbl_entry get (impl_client_bytes ptr) ∗ fntbl_entry ptr (bytes_pointer_body e) ∗
      fntbl_entry check (impl_client_bytes_size view) ∗ bytes_status_entries view e ∗
      bytes_drop token d r drop)%I.

  Definition bytes_string_views get check drop p s old bs (R : iProp Σ) :=
    (WP call_ptr get p {{ v, ⌜v = val_of_loc (p +ₗ 32)⌝ ∗
      read_loan (p +ₗ 32) (byte_val <$> bs) v
        (WP call_three check p (val_of_loc s) NULL_loc {{ status,
          ⌜val_to_Z status i32 = Some 0⌝ ∗ pointer_out s (Some old) (Some v) ∗
          read_loan (p +ₗ 32) (byte_val <$> bs) v (WP call_ptr drop p {{ _, R }}) }}) }})%I.

  (* A string freshly copied from a C source cannot have an embedded
     zero. The check with no size output therefore succeeds, needs no
     error setter and writes the address seen by the first client. *)
  Theorem wp_bytes_string_views d e r get ptr check view drop p s old bs flags (R : iProp Σ) :
    bytes_flag flags = true -> byte0 ∉ bs ->
    bytes_string_readers d e r get ptr check view drop -∗
    type_flags (bn_type d) flags -∗ release_fields (bn_runtime d) r (bn_type d) -∗
    bytes_loaded token d p bs -∗ pointer_out s (Some old) None -∗
    (type_flags (bn_type d) flags -∗ release_fields (bn_runtime d) r (bn_type d) -∗ R) -∗
    bytes_string_views get check drop p s old bs R.
  Proof.
    iIntros (Hflag Hclean) "(Hget & Hptr & Hcheck & (Hview & #Hmembers & Hgetters & Hscan) & Hdrop)
      Hflags Hfields Hloaded Hout Hnext".
    iApply (wp_forward_ptr with "Hget").
    iPoseProof (wp_bytes_loaded _ _ _ _ _ _ _ Hflag
      with "Hptr Hmembers Hflags Hloaded") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[Hflags Hloan]".
    iAssert (⌜v = val_of_loc (p +ₗ 32)⌝)%I as %->.
    { iDestruct "Hloan" as "[%Hv (%k & %xs & %frac & %Hdata & _)]".
      iPureIntro. destruct Hdata as [Hk [Hnz _]].
      have Hsame : k = p +ₗ 32 by congruence. subst k.
      destruct (val_of_to_loc _ _ Hv) as [->|[_ Hnull]]; first done.
      rewrite Hnull in Hnz. done. }
    iSplit; first done. iApply (read_loan_wand with "Hloan"). iIntros "Hloaded".
    iApply (wp_forward [("receiver", PtrOp); ("data", PtrOp); ("length", PtrOp)]
      check view [val_of_loc p; val_of_loc s; val_of_loc NULL_loc] with "Hcheck");
      [check_forwarder|check_arguments|].
    iApply (wp_bytes_loaded_status token d e view p flags bs s NULL_loc old None _ Hflag
      with "Hview Hmembers Hgetters Hscan Hflags Hloaded Hout [//]").
    iIntros "Hflags Hout _ Hloan". rewrite /bytes_validate /= (bytes_nul_clean _ Hclean).
    iSplit; first done. iFrame "Hout". iApply (read_loan_wand with "Hloan"). iIntros "Hloaded".
    iPoseProof (wp_drop_loaded with "Hdrop Hfields Hloaded") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "Hfields". by iApply ("Hnext" with "Hflags Hfields").
  Qed.
End Views.
