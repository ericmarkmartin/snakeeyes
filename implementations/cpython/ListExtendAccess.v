From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Construction SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CPython Require Import ReservePool ReferenceCounts ReleaseCounts CountedIdentity
  SizeDispatch TruthDispatch ListRows ListRuntime ListExtendView ListExtendLoan.

Local Open Scope Z_scope.

Definition extension_family (is_list : bool) := if is_list then ListPayload else TuplePayload.

Section Access.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation counts := (physical_counts ptr (λ _, outside)).
  Implicit Types (w : sequence_world Id) (x y : Id) (header : sequence_header Id)
    (xs ys : list Id) (roots : gmultiset Id).


  Definition extension_extra (is_list : bool) y header ys :=
    if is_list then emp%I else
      (∃ flags src frac, extension_view false (ptr y) (ptr (sequence_class header))
        flags src frac (ptr <$> ys))%I.

  Lemma borrow_extension is_list w x y header ys :
    x ≠ y -> payloads w !! y = Some (header, Published (extension_family is_list) ys) ->
    extension_extra is_list y header ys -∗
    extension_loan token γ η ptr is_list (ptr y) (ptr (sequence_class header)) w x ys
      (extension_extra is_list y header ys).
  Proof.
    destruct is_list; intros Hne Hy.
    - iIntros "_". by iApply extension_from_list.
    - iDestruct 1 as (flags src frac) "Hview".
      iPoseProof (extension_from_tuple token γ η ptr _ x _ _ _ _ _ _ Hy with "Hview") as "Hloan".
      iIntros (roots) "Hseq Hrest".
      iDestruct ("Hloan" with "Hseq Hrest") as (f p q Hlive) "(Hseq & Hview & Hrestore)".
      iExists f, p, q. iFrame "Hseq Hview". iSplit; first done.
      iIntros "Hview". iDestruct ("Hrestore" with "Hview") as "[$ Hview]".
      iExists flags, src, frac. done.
  Qed.

  Lemma sequence_addresses w roots x header phase :
    payloads w !! x = Some (header, phase) ->
    sequence_store γ η w roots -∗
    ⌜live (sequence_heap w) x ∧ live (sequence_heap w) (sequence_class header)⌝.
  Proof.
    iIntros (Hx) "(%Hconsistent & Hobj & _)".
    iDestruct (store_closed with "Hobj") as %Hclosed.
    iPureIntro. have Hx' := Hconsistent _ _ _ Hx.
    split; first by eexists.
    apply (proj1 (Hclosed _ _ Hx')). left. by apply sequence_class_edge.
  Qed.

  (* Both dispatchers compare the iterable class against PyList_Type
     first. The represented exact list receiver supplies that class even
     when the source is a tuple. *)
  Lemma open_extension is_list w x y hx hy xs ys :
    x ≠ y -> payloads w !! x = Some (hx, Published ListPayload xs) ->
    payloads w !! y = Some (hy, Published (extension_family is_list) ys) ->
    runtime w None -∗ extension_extra is_list y hy ys -∗
    ∃ R, ⌜(ptr x).2 ≠ (ptr y).2⌝ ∗
      valid_pointer R (ptr x) ∗ valid_pointer R (ptr y) ∗
      valid_pointer R (ptr (sequence_class hx)) ∗ valid_pointer R (ptr (sequence_class hy)) ∗
      object_type (ptr y) (ptr (sequence_class hy)) ∗ R ∗
      (object_type (ptr y) (ptr (sequence_class hy)) -∗ R -∗
        runtime w None ∗ extension_extra is_list y hy ys).
  Proof.
    iIntros (Hne Hx Hy) "Hw Hextra".
    iDestruct "Hw" as (roots pool Hr) "(Hseq & Hcounts & Hupper & Hrows & Hpool)".
    iDestruct (sequence_addresses _ _ _ _ _ Hx with "Hseq") as %[Hlx Htx].
    iDestruct (sequence_addresses _ _ _ _ _ Hy with "Hseq") as %[Hly Hty].
    iDestruct (separate_headers ptr _ _ _ Hlx Hly with "Hupper") as %Hseparate.
    iEval (rewrite /list_rows (big_sepM_delete _ _ _ _ Hx)) in "Hrows".
    iDestruct "Hrows" as "[[Hpub Hentry] Hrest]".
    iPoseProof (borrow_extension is_list _ _ _ _ _ Hne Hy with "Hextra") as "Hloan".
    iDestruct ("Hloan" with "Hseq Hrest") as (flags src frac Hlive)
      "(Hseq & (%Hf & [Htype Hflags] & Hlen & Hitems) & Hrestore)".
    iExists (counts (sequence_heap w) roots). iSplit; first by iPureIntro; naive_solver.
    iSplit; first by iIntros "!>"; iApply counted_alive.
    iSplit; first by iIntros "!>"; iApply counted_alive.
    iSplit; first by iIntros "!>"; iApply counted_alive.
    iSplit; first by iIntros "!>"; iApply counted_alive.
    iFrame "Htype Hcounts". iIntros "Htype Hcounts".
    iDestruct ("Hrestore" with "[Htype Hflags Hlen Hitems]") as "[Hrest $]"; first by iFrame.
    iPoseProof (close_list_row _ _ _ _ _ _ _ _ Hx with "Hpub Hentry Hrest") as "Hrows".
    iExists roots, pool. by iFrame.
  Qed.
End Access.
