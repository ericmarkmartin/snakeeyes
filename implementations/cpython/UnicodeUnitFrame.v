From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Indexed TwoArgs.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell UnicodeUnit UCS4Frame
  UnicodeCopyCases UnicodeKindFrame UnicodeUnitsCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record uu_symbols := UUSymbols {
  uu_data : loc; uu_new : loc; uu_single : loc; uu_copy : loc;
  uu_max : loc; uu_empty : loc
}.

Definition uu_body e width :=
  let d := uu_data e in let n := uu_new e in let c := uu_copy e in
  let k := uu_single e in let m := uu_max e in let z := uu_empty e in
  match width with
  | ByteWidth => impl__PyUnicode_FromUCS1 d n k c m z
  | ShortWidth => impl__PyUnicode_FromUCS2 d n c m k z
  | LongWidth => impl__PyUnicode_FromUCS4 d n c m k z
  end.

Record uu_frame := UUFrame {
  uf_units : loc; uf_count : loc; uf_res : loc; uf_max : loc;
  uf_to_byte : convert_slots; uf_to_short : convert_slots
}.

(* Each possible narrowing uses its own five macro temporaries. *)
Definition uu_locals width f :=
  let x := uf_to_byte f in let y := uf_to_short f in
  uf_res f :: uf_max f ::
    match width with
    | ByteWidth => []
    | ShortWidth => [cv_iter x; cv_end x; cv_until x; cv_out x; cv_count x]
    | LongWidth => [cv_iter x; cv_out y; cv_until y; cv_end x; cv_until x;
        cv_end y; cv_iter y; cv_out x; cv_count x; cv_count y]
    end.

Definition uu_blocks e width f :=
  indexed_blocks (uu_body e width) "u" "size" (uf_units f) (uf_count f) (uu_locals width f).

Lemma uu_local_vars e width a b (locals : list loc) :
  length locals = length (f_local_vars (uu_body e width)) ->
  ∃ f, uf_units f = a ∧ uf_count f = b ∧ uu_locals width f = locals.
Proof.
  intros Hlen. set dummy := ConvertSlots a a a a a a.
  destruct width.
  - destruct locals as [|r [|h [|? ?]]]; try discriminate.
    by exists (UUFrame a b r h dummy dummy).
  - destruct locals as [|r [|h [|i [|z [|j [|p [|n [|? ?]]]]]]]]; try discriminate.
    by exists (UUFrame a b r h (ConvertSlots a i p z j n) dummy).
  - destruct locals as [|r [|h [|i [|p' [|j' [|z [|j [|z' [|i' [|p [|n [|n' [|? ?]]]]]]]]]]]]];
      try discriminate.
    by exists (UUFrame a b r h (ConvertSlots a i p z j n) (ConvertSlots a i' p' z' j' n')).
Qed.

Section Frame.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition uu_temps width f :=
    match width with
    | ByteWidth => True%I
    | ShortWidth => cw_temps (uf_to_byte f)
    | LongWidth => (cw_temps (uf_to_byte f) ∗ cw_temps (uf_to_short f))%I
    end.

  Definition uu_free width f :=
    (uf_res f ↦|void*| ∗ uf_max f ↦|it_layout (unit_type width)| ∗ uu_temps width f)%I.

  Definition uu_post width f Φ r :=
    (uf_units f ↦|void*| ∗ uf_count f ↦|it_layout i64| ∗ uu_free width f ∗ Φ r)%I.

  Lemma uu_frame_cells e width f :
    indexed_locals (uu_body e width) (uu_locals width f) ⊣⊢ uu_free width f.
  Proof.
    destruct width; rewrite /indexed_locals /uu_locals /uu_free /uu_temps /cw_temps /=.
    - by iSplit; iIntros "(Hr & Hm & _)"; iFrame.
    - iSplit.
      + iIntros "(Hr & Hm & Hi & Hz & Hj & Hp & Hn & _)". by iFrame.
      + iIntros "(Hr & Hm & Hi & Hp & Hz & Hj & Hn)". by iFrame.
    - iSplit.
      + iIntros "(Hr & Hm & Hi & Hp' & Hj' & Hz & Hj & Hz' & Hi' & Hp & Hn & Hn' & _)".
        by iFrame.
      + iIntros "(Hr & Hm & (Hi & Hp & Hz & Hj & Hn) & Hi' & Hp' & Hz' & Hj' & Hn')".
        by iFrame.
  Qed.

  Lemma wp_uu_frame api e width d n Φ :
    fntbl_entry api (uu_body e width) -∗
    (∀ f, pointer_word (uf_units f) d -∗ integer_field (uf_count f) i64 n -∗
      uu_free width f -∗ WPs Goto "#0" {{ uu_blocks e width f, uu_post width f Φ }}) -∗
    uk_call api d n Φ.
  Proof.
    iIntros "Hfn Hnext" (nv Hn).
    iApply (wp_indexed_frame (uu_body e width) "u" "size" _ _ _ _ _
      ltac:(by destruct width) ltac:(by destruct width) Hn with "Hfn").
    iIntros (a b locals Ha Hb) "Ha Hb Hloc".
    iDestruct (big_sepL2_length with "Hloc") as %Hlen.
    destruct (uu_local_vars _ _ a b _ Hlen) as [f [<- [<- <-]]].
    iEval (rewrite uu_frame_cells) in "Hloc".
    iApply (wps_wand _ _ _ (uu_post width f Φ) with "[-]").
    - iApply ("Hnext" with "[$Ha] [Hb] Hloc"); first done.
      iSplit; first done. iExists nv. by iFrame.
    - iIntros (r) "(Ha & Hb & Hloc & Hr)". rewrite /indexed_post uu_frame_cells. by iFrame.
  Qed.
End Frame.
