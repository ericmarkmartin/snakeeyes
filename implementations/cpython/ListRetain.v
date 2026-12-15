From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Reference.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool
  ListRows ListRuntime Increment ReferenceCode Retain.

Local Open Scope Z_scope.

Section ListRetain.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Section Rows.
  Variable rows : sequence_world Id -> iProp Σ.
  Local Notation runtime := (list_runtime_rows γ η ptr outside resident reserve rows).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation receiver := (list_handle γ ptr resident).

  Lemma rows_retain_live x w err :
    live (sequence_heap w) x -> runtime w err -∗
    can_retain (ptr x) (owned (ptr x) x ∗ runtime w err).
  Proof.
    iIntros (Hlive) "Hw".
    iDestruct "Hw" as (roots pool Hr) "(Hseq & Hcounts & Hupper & Hrows & Hreserve)".
    iDestruct (expose_count _ _ _ _ _ Hlive with "Hcounts") as (n Hpos) "[Hcount Hclose]".
    iExists n. iFrame "Hcount". iSplit; first done. iIntros "Hcount".
    iMod (root_from_sequence _ _ _ _ _ Hlive with "Hseq") as "[Hseq Hroot]".
    iModIntro. iSplitL "Hroot"; first by iFrame.
    iExists (roots ⊎ {[+ x +]}), pool. iFrame. iSplit; first done. by iApply "Hclose".
  Qed.

  Lemma rows_argument_counts : ⊢ argument_counts runtime receiver owned.
  Proof.
    iIntros "!>" (p x w err _) "Hp Hw".
    iAssert (⌜p = ptr x ∧ live (sequence_heap w) x⌝)%I as %[-> Hlive].
    { iDestruct "Hw" as (roots pool Hr) "[Hseq _]".
      by iApply (list_handle_live with "Hseq Hp"). }
    iPoseProof (rows_retain_live _ _ _ Hlive with "Hw") as "Hcount".
    iApply (can_retain_mono with "Hcount"). by iIntros "$".
  Qed.

  End Rows.

  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation receiver := (list_handle γ ptr resident).

  Lemma list_retain_live x w err :
    live (sequence_heap w) x -> runtime w err -∗
    can_retain (ptr x) (owned (ptr x) x ∗ runtime w err).
  Proof. by apply (rows_retain_live (list_rows token γ η ptr)). Qed.

  Lemma list_argument_counts : ⊢ argument_counts runtime receiver owned.
  Proof. by apply (rows_argument_counts (list_rows token γ η ptr)). Qed.

  Lemma list_borrowed_counts :
    ⊢ borrowed_counts runtime owned (λ w, live (sequence_heap w)) (λ _ x, ptr x).
  Proof.
    iIntros "!>" (w x err Hlive _) "Hw". by iApply (list_retain_live with "Hw").
  Qed.

  Lemma wp_list_incref api xinc inc :
    fntbl_entry api (impl_Py_IncRef xinc) -∗ fntbl_entry xinc (impl_Py_XINCREF inc) -∗
    fntbl_entry inc impl_Py_INCREF -∗ incref_spec runtime receiver owned api.
  Proof.
    iIntros "Hapi Hxinc Hinc". iApply (wp_Py_IncRef with "Hapi Hxinc Hinc []").
    by iApply list_argument_counts.
  Qed.
End ListRetain.
