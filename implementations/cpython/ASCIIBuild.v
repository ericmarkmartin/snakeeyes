From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text Representation.
From SnakeEyes.CPython Require Import CreatedText ASCIIBuffer ASCIIStorage UTF8Frame
  UTF8Allocation UTF8Build.

Local Open Scope Z_scope.

Section Build.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : text_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.

  (* A short input takes the cache path and needs no scanner bounds.
     A successful longer allocation must provide writable data and a
     publication rule for the initialized bytes. *)
  Definition storage_support e copy rt p iv data w :=
    match data with
    | [] | [_] => ascii_support model runtime owned e rt p iv data w
    | _ =>
      (scan_entries e copy p ∗
        (runtime w None -∗ WP new_ascii e iv {{
          ascii_space (unavailable_text model runtime data w)
            (ascii_target e p data (created_text model runtime owned data w)) }}))%I
    end.

  Definition storage_limit p (data : text) :=
    match data with [] | [_] => True%I | _ => scan_limit p data end.

  Lemma storage_limit_scan p data :
    scan_limit p data -∗ storage_limit p data.
  Proof. destruct data as [|a [|b tl]]; by iIntros. Qed.

  Theorem storage_support_ascii e copy rt p iv data w :
    val_to_Z iv i64 = Some (character_count data) -> Forall ascii_range data ->
    storage_limit p data -∗ storage_support e copy rt p iv data w -∗
    ascii_support model runtime owned e rt p iv data w.
  Proof.
    intros Hi Hall. destruct data as [|a [|b tl]]; [by iIntros|by iIntros|].
    iIntros "#Hlimit [Hentries Halloc] Hw".
    iApply (wp_wand with "(Halloc Hw)"). iIntros (v) "[Hfail|Hok]"; first by iLeft.
    iRight. iDestruct "Hok" as (u Hu) "[Htest Htarget]".
    iExists u. iFrame "Htest". iSplit; first done.
    have Hlen := proj2 (val_to_Z_in_range _ _ _ Hi).
    by iApply (scan_copy_full e copy p (a :: b :: tl) _ u ltac:(done) Hall Hlen
      with "Hentries Hlimit Htarget").
  Qed.
End Build.
