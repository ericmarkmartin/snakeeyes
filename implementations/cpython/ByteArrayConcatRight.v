From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects BufferExports.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Binary.
From SnakeEyes.CPython Require Import SizeDispatch ByteArrayHeap ByteArrayRuntime ByteArrayAcquire
  ByteArrayConcatCode ByteArrayConcatFrame ByteArrayConcatRelease ByteArrayConcatError
  ByteArrayConcatBuffer ByteArrayConcatPair ByteArrayConcatFailure ByteArrayConcat.
Require SnakeEyes.Examples.StringMutation.Code.

Section Right.
  Context `{Countable Id, !objectsG Σ Id, !refinedcG Σ, !ghost_mapG Σ loc (export_view Id loc)}.
  Variable d : bytearray_description Id.
  Variable γ : object_names.
  Variable κ : gname.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable f : array_get_link.
  Local Notation state := (ac_state d γ κ ptr outside f).
  Local Notation owner := (ac_owner d γ ptr).
  Local Notation receiver := (array_receiver d γ ptr).
  Implicit Types (Q : iProp Σ).

  (* The left receiver is already exported. Borrow its type field from
     the counted input heap for the two-name diagnostic, and restore
     that field before entering the checked formatting adapter. *)
  Definition ac_right_report e h k Q :=
    (fntbl_entry (ac_type e) impl_Py_TYPE ∗
      ∃ exc u left right,
        let fields := ac_error_fields e h k exc (array_type d) u left right in
        (object_type h (array_type d) -∗ fields) ∗
        (fields -∗ object_type h (array_type d) ∗
          WP Call (Val (ac_report e)) [Val exc; Val (ac_message e); Val right; Val left]
            {{ _, Q }}))%I.

  Lemma ac_right_diagnostic e h k x w Q :
    receiver h x -∗ state w -∗ ac_right_report e h k Q -∗
    ac_diagnostic e h k (receiver h x ∗ state w ∗ Q).
  Proof.
    iIntros "Hh Hw [Htype Hreport]".
    iDestruct (known_array with "Hh Hw") as %(-> & Hx & Hlive).
    iDestruct (open_array _ _ _ _ _ _ _ _ _ _ Hx Hlive with "Hw")
      as "((%Hbounds & Hobj & Hrow) & Hslots & Hrestore)".
    iDestruct "Hreport" as (exc u left right) "[Hread Hcall]".
    iFrame "Htype". iExists exc, (array_type d), u, left, right.
    iSplitL "Hread Hobj"; first by iApply "Hread".
    iIntros "Hfields". iDestruct ("Hcall" with "Hfields") as "[Hobj Hcall]".
    iPoseProof ("Hrestore" with "[$Hobj $Hrow] Hslots") as "Hw"; first done.
    iApply (wp_wand with "Hcall"). by iIntros (v) "HQ"; iFrame.
  Qed.

  Theorem wp_array_concat_right_failure client api e h k x w Q :
    fntbl_entry client (Code.impl_client_array_concat api) -∗ fntbl_entry api (ac_body e) -∗
    ac_buffer_code d f e -∗ owner h x -∗ state w -∗
    ac_refusal (ag_get f) k (ac_right_report e h k Q) -∗
    WP call_pair client h k {{ v, ⌜v = val_of_loc NULL_loc⌝ ∗ owner h x ∗ state w ∗ Q }}.
  Proof.
    iIntros "Hclient Hfn #Hio [Hh Hroot] Hw Hfail".
    iDestruct (known_array with "Hh Hw") as %(_ & Hx & Hlive).
    iAssert (⌜0 ≤ array_length d x⌝%I) as %Hn.
    { iDestruct (open_array _ _ _ _ _ _ _ _ _ _ Hx Hlive with "Hw")
        as "(([_ $] & _) & _)". }
    iPoseProof "Hio" as "(%Hapi & (_ & #Hget & #Htype & _) & _)".
    iEval (rewrite -Hapi) in "Hget".
    iApply (wp_client_array_concat (λ _ _ _, False%I) with "Hclient Hfn").
    iIntros (s) "Ha Hb". iApply (ac_buffer_get with "Hio Hh Hw Ha").
    iIntros "Hh Hw Ha". iApply (ac_refuse with "Hget Htype Hb Hfail").
    iIntros "Hb Hreport". iPoseProof (ac_right_diagnostic with "Hh Hw Hreport") as "Hreport".
    iApply (ac_after_report with "Hreport"). iIntros "(Hh & Hw & HQ)".
    iApply (ac_buffer_close with "Hio Hroot Ha Hw"); [done|done|].
    iIntros "Hroot Hw". iApply (ac_skip with "Hb"). by iFrame.
  Qed.
End Right.
