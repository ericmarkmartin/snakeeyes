From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Binary Stack Branch IntBranch Ssize PointerArray.
From SnakeEyes.CPython Require Import Fields SizeDispatch Probe SequenceCheck Payload
  ReserveCells ListCells ListSlots ListExtendCode ListExtendFrame ListExtendLoop ListExtendSource
  ListResizeFrame ListExtendCopy ListExtendSpace.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Fast.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.


  (* Empty sources return before reading the receiver. On success the
     pre-existing storage and extension slots are handed off to the copy
     loop. Failure preserves ownership of both input rows. *)
  Definition extension_cases e p q t flags is_list (ys : list loc) (Φ : val -> iProp Σ) :=
    let n := Z.of_nat (length ys) in
    (source_fields q t flags -∗ source_length is_list q n -∗
     if decide (ys = []) then Φ (i2v 0 i32) else
       ∃ base cap xs R S,
         let m := Z.of_nat (length xs) in let after := extension_capacity base m n cap in
         ⌜0 < m+n ≤ max_int i64⌝ ∗
         list_header p base m cap ∗ list_slots token base xs cap ∗
         extension_space token e p base xs cap n R S ∗
         ((list_header p base m cap -∗ list_slots token base xs cap -∗ R -∗ Φ (i2v (-1) i32)) ∧
          (∀ fresh, list_header p fresh (m+n) after -∗ list_slots token fresh xs after -∗ S -∗
            ∃ src frac, extension_copy token e p q t flags is_list fresh after xs src frac ys Φ)))%I.

  Lemma wps_extension_nonempty e f p q t flags is_list ys Φ :
    feature flags (1 ≪ 25) = is_list -> ys ≠ [] ->
    extension_readers e is_list -∗
    extension_args f p q -∗ extension_scratch f -∗
    xf_m f ↦|it_layout i64| -∗ number (xf_n f) (length ys) -∗
    source_fields q t flags -∗ source_length is_list q (length ys) -∗
    extension_cases e p q t flags is_list ys Φ -∗
    WPs Goto "#1" {{ extension_blocks e f, extension_post e f Φ }}.
  Proof.
    intros Hflag Hys.
    iIntros "#Hreads Hargs Hscratch Hm Hn Hfields Hlen Hcases".
    iPoseProof "Hreads" as "(_ & _ & #Hsize & _)".
    rewrite /extension_cases decide_False; last done.
    iDestruct ("Hcases" with "Hfields Hlen") as (base cap xs R S)
      "(%Hfit & Hheader & Hslots & Hspace & Hafter)".
    iAssert (⌜base = NULL_loc -> Z.of_nat (length xs) = 0⌝)%I as %Hnull.
    { iIntros (->). iPoseProof (slots_address with "Hslots") as "H".
      iEval (rewrite decide_True; last done) in "H". iDestruct "H" as %[-> _]. done. }
    have Hroom := extension_capacity_room _ _ _ cap Hnull Hfit.
    have Hpos : 0 < Z.of_nat (length ys) by destruct ys; [done|rewrite /=; lia].
    have Hn : 0 < Z.of_nat (length ys) ≤ max_int i64 by lia.
    iApply (wps_extension_space token _ _ _ _ _ _ _ _ _ _ _ Hfit
      with "Hsize Hargs Hscratch Hm Hn Hheader Hslots Hspace").
    iSplit; first by iDestruct "Hafter" as "[$ _]".
    iIntros (fresh) "Hheader Hslots HS (Hargs & Hscratch & Hm & Hn)".
    iDestruct "Hafter" as "[_ Hafter]".
    iDestruct ("Hafter" with "Hheader Hslots HS") as (src frac) "Hcopy".
    by iApply (wps_extension_copy token _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hflag Hn Hroom
      with "Hreads Hargs Hscratch Hm Hn Hcopy").
  Qed.

  Theorem wp_list_extend_fast e api p q t flags is_list ys Φ :
    feature flags (1 ≪ 25) = is_list ->
    fntbl_entry api (extension_body e) -∗ extension_readers e is_list -∗
    source_fields q t flags -∗ source_length is_list q (length ys) -∗
    extension_cases e p q t flags is_list ys Φ -∗
    WP call_pair api p q {{ Φ }}.
  Proof.
    iIntros (Hflag) "Hapi #Hreads Hfields Hlen Hcases".
    iApply (wp_extension_frame with "Hapi").
    iIntros (f) "((Ha & [%Hb Hb]) & Hscratch & Hm & Hn)".
    iPoseProof (read_extension_length e _ q t flags is_list (length ys) Hb Hflag
      with "Hreads") as "#Hsource".
    extension_jump. wps_bind. iApply ("Hsource" with "[$Hb $Hfields $Hlen]").
    iIntros (nv Hnv) "(Hb & Hfields & Hlen)".
    iApply (wps_store _ _ _ (IntOp i64) with "Hn"); first exact (val_to_Z_length _ _ _ Hnv).
    iIntros (Hn) "Hn". wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hn Hnv with "Hn"). iIntros "Hn".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wp_int_eq _ _ _ (Z.of_nat (length ys)) 0); [done|done|]. iNext.
    iAssert (extension_args f p q) with "[Ha Hb]" as "Hargs".
    { rewrite /extension_args /pointer_word. by iFrame. }
    destruct (decide (ys = [])) as [->|Hys].
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      extension_jump. iApply wps_return.
      iApply (extension_close _ _ p q with "[Hargs Hscratch Hm Hn] (Hcases Hfields Hlen)").
      iPoseProof (number_layout (xf_n f) 0 with "[Hn]") as "Hn".
      { iExists nv. by iFrame. }
      rewrite /extension_start. by iFrame.
    - have Hne : Z.of_nat (length ys) ≠ 0 by destruct ys; done.
      rewrite bool_decide_false; last done.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. extension_jump.
      iApply (wps_extension_nonempty _ _ _ _ _ _ _ _ _ Hflag Hys
        with "Hreads Hargs Hscratch Hm [Hn] Hfields Hlen Hcases").
      iExists nv. by iFrame.
  Qed.
End Fast.
