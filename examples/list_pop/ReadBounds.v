From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CPython Require Import ReferenceCounts ReservePool ListRuntime.
From SnakeEyes.Iris Require Import ReuseInput.
From SnakeEyes.CAPI Require Import Indexed Array Reference.
From SnakeEyes.Examples.ListPop Require Import Calls.

(* A root witnesses logical liveness. The count cell for the same
   live identity supplies the physical bounds needed for a C null
   test. Keep those bounds with the reference after a strong read. *)
Section Bounds.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation receiver := (list_handle γ ptr resident).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation alive := (λ w, live (sequence_heap w)).
  Local Notation address := (λ (_ : sequence_world Id) x, ptr x).

  Definition tested_reference p x : iProp Σ :=
    (owned p x ∗ loc_in_bounds p 0)%I.

  Lemma counted_bounds p x w err :
    owned p x -∗ runtime w err -∗ loc_in_bounds p 0.
  Proof.
    iIntros "[-> Hroot] Hw".
    iDestruct "Hw" as (roots pool Hr) "(Hseq & Hcounts & _)".
    iDestruct (sequence_root_live with "Hseq Hroot") as %Hlive.
    iDestruct (expose_count _ _ _ _ _ Hlive with "Hcounts") as (k _) "[[Hb _] _]".
    iApply (loc_in_bounds_shorten with "Hb"). lia.
  Qed.

  Lemma test_counted :
    ⊢ owned_test tested_reference wp_if_precond.
  Proof.
    iIntros "!>" (p x) "[Ho #Hb]". iSplitR; first by iApply wp_if_precond_alloc.
    by iFrame "Ho Hb".
  Qed.

  Lemma bounded_read arrays get i :
    read_position arrays runtime receiver owned alive address get i -∗
    read_position arrays runtime receiver tested_reference alive address get i.
  Proof.
    iIntros "Hget" (p iv items x w Hi Hitems) "Hp Hw".
    iPoseProof ("Hget" $! p iv items x w with "[//] [//] Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hread) "H". iExists out, after. iSplit; first done.
    destruct out as [y|e]; last done.
    iDestruct "H" as "(%Hb & Ho & Hw)". iSplit; first done.
    iDestruct "Ho" as (q Hq) "Ho".
    iPoseProof (counted_bounds with "Ho Hw") as "#Hbounds".
    iFrame "Hw". iExists q. iFrame "Ho Hbounds". done.
  Qed.

  Lemma bounded_drop release dec :
    decref_spec runtime owned release dec -∗ decref_spec runtime tested_reference release dec.
  Proof.
    iIntros "#Hdec !>" (v obj w err) "Ho Hw".
    iApply ("Hdec" with "[Ho] Hw"). destruct obj as [y|]; last done.
    iDestruct "Ho" as (q Hq) "[Ho _]". iExists q. by iFrame.
  Qed.
End Bounds.
