From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs StringBuffers Memory.
From SnakeEyes.CPython Require Import UnicodeData UnicodeUnit UCS4Header UTF8ViewFields
  UTF8ViewSource UTF8FillBuffer UTF8FillFrame UTF8FillResult UTF8FillEncode UTF8FillRows.

Local Open Scope Z_scope.

Section Profile.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : buffer_model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable e : fill_env.
  Variable h : loc.
  Variable path : unicode_path.
  Variable width : unicode_width.
  Variable x : O.
  Variable w : W.
  Variable s : text.
  Let cm := codecs model.
  Let tm := strings cm.
  Let n := character_count s.
  Local Notation finished := (view_filled model runtime receiver h x w s).

  Definition writer_failure :=
    (receiver h x ∗ ∃ err after,
      ⌜cache model x w (Raised err) after ∨
        (existsb surrogate s = true ∧ fail model Surrogate w err after)⌝ ∗
      runtime after (Some err))%I.

  (* The runtime supplies the failure handler and the update
     attaching a new allocation. It regains the block and ticket
     only when the borrow is closed. *)
  Definition writer_effect bytes :=
    ((cache_record h path width n NULL_loc 0 -∗
        WP Call (Val (fe_nomem e)) [] {{ _, writer_failure }}) ∧
     (∀ k, published_cache token h path width n k bytes -∗
       receiver h x ∗ ∃ after,
       ⌜cache model x w (Returned k) after ∧ location model UTF8View after x = Some k ∧
         utf8_cache tm after x = Some (byte_val <$> bytes) ∧ payload tm after x = Some s⌝ ∗
       published_cache token h path width n k bytes ∗
       (published_cache token h path width n k bytes -∗ runtime after None)))%I.

  Definition writer_publication bytes :=
    (⌜encode_relation cm w UTF8 None x s (byte_val <$> bytes)⌝ ∗
      ucs_header h path width n ∗ writer_effect bytes)%I.

  Definition writer_return wr (v : val) :=
    ((⌜val_to_loc v = Some NULL_loc⌝ ∗ writer_cleanup e wr writer_failure) ∨
     (∃ route bytes,
       ⌜v = val_of_loc (writer_end wr route bytes) ∧ Z.of_nat (length bytes) < max_int i64⌝ ∗
       view_cache h NULL_loc 0 ∗ writer_payload wr route bytes ∗
       (writer_payload wr route bytes -∗ writer_cleanup e wr (writer_publication bytes))))%I.

  Definition writer_call :=
    (∀ wr nv, ⌜val_to_Z nv i64 = Some n⌝ -∗ writer_slot wr -∗
      WP encode_to e width wr h (data_pointer h path) nv {{ writer_return wr }})%I.

  Lemma writer_failure_status : writer_failure -∗ finished (-1).
  Proof. iIntros "[$ Hbad]". iRight. by iFrame. Qed.

  Lemma writer_commit bytes :
    path ≠ CompactData true ->
    writer_publication bytes -∗ after_writer token e h bytes finished.
  Proof.
    iIntros (Hpath) "(%Hencode & Hheader & Hcases)". iSplit.
    - iDestruct "Hcases" as "[Hnomem _]". iIntros "Hcache".
      iApply (wp_wand with "(Hnomem [$Hheader $Hcache])").
      iIntros (v) "Hfail". by iApply writer_failure_status.
    - iDestruct "Hcases" as "[_ Hcommit]". iIntros (k) "Hcache Hblock".
      iDestruct ("Hcommit" $! k with "[$Hheader $Hcache $Hblock]") as "[$ Hstore]".
      iDestruct "Hstore" as (after Hstep) "[Hstored Hrestore]".
      iLeft. iSplit; first done. iExists k, (byte_val <$> bytes), after. iSplit.
      { iPureIntro. by destruct Hstep as [Hcache' Hrest]. }
      by iApply (published_cache_loan _ _ _ _ _ _ _ _ Hpath with
        "Hstored Hrestore").
  Qed.

  Lemma writer_profile :
    path ≠ CompactData true ->
    writer_call -∗ fill_encoder token e h (data_pointer h path) width n finished.
  Proof.
    iIntros (Hpath) "Hcall". iIntros (wr nv Hnv) "Hwriter".
    iApply (wp_wand with "(Hcall [//] Hwriter)"). iIntros (v) "[Hbad|Hok]".
    - iLeft. iDestruct "Hbad" as "[$ Hdrop]".
      iApply (wp_wand with "Hdrop"). iIntros (r) "[$ Hfail]". by iApply writer_failure_status.
    - iDestruct "Hok" as (route bytes [-> Hn]) "(Hcache & Hpayload & Hdrop)".
      iApply (encoded_output_ready _ _ _ _ _ _ _ Hn).
      iFrame "Hcache Hpayload". iIntros "Hpayload". iApply (wp_wand with "(Hdrop Hpayload)").
      iIntros (r) "[$ Hpublish]". by iApply writer_commit.
  Qed.
End Profile.
