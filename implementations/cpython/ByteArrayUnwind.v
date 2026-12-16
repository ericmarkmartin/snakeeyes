From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary BufferLayout.
From SnakeEyes.CPython Require Import IntegerCell ObjectRelease ByteArrayExports
  ByteArrayNewFrame ByteArrayNewStorage ByteArrayNewAllocate ByteArrayNewRow
  ByteArrayNewHeader ByteArrayDropBlocks ByteArrayReclaim ByteArrayNewRelease
  ByteArrayGrantNew.

Local Open Scope Z_scope.

Section Unwind.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* The last word supplied by the allocator is still untouched
     when PyMem_Malloc returns NULL. Neither size nor capacity nor
     logical start has to be readable in order to reclaim this row. *)
  Lemma unwind_array e r d p n data (Φ : val -> iProp Σ) :
    array_release_services token (an_dec e) (array_rt e) r d -∗
    granted_array token e p -∗ release_fields (array_rt e) r (an_type e) -∗
    ((release_fields (array_rt e) r (an_type e) -∗ WP Call (Val (an_oom e)) [] {{ Φ }}) ∧
      (release_fields (array_rt e) r (an_type e) -∗ array_owned token e p -∗ array_row token p n data -∗
        Φ (val_of_loc p))) -∗
    array_paths token e p n data Φ.
  Proof.
    iIntros "Hrelease (Howner & Hunused & Hdata & [#Hp Hexports]) Hfields Hpaths".
    iFrame "Hp Hdata". iSplit.
    - destruct (decide (n = 0%nat)); first done.
      iDestruct "Hpaths" as "[Hfail _]". iIntros "Hcell".
      iPoseProof (wp_array_dispose with "Hrelease Hfields Howner [Hunused Hexports Hcell]")
        as "Hcall".
      { iFrame "Hunused Hp Hexports". iExists NULL_loc. iFrame "Hcell". by rewrite decide_True. }
      iApply (wp_wand with "Hcall"). iIntros (v) "Hfields". by iApply "Hfail".
    - iDestruct "Hpaths" as "[_ Hsuccess]".
      iDestruct "Hunused" as "(Hsize & Halloc & Hstart)".
      iPoseProof (forget_integer with "Hexports") as "Hexports".
      iFrame "Hsize Halloc Hstart Hexports". by iApply ("Hsuccess" with "Hfields Howner").
  Qed.
End Unwind.
