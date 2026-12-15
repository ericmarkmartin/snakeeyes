From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Memory ObjectInit.
From SnakeEyes.Iris Require Import ObjectInit.
From SnakeEyes.CAPI Require Import Memory ObjectInit.
From SnakeEyes.CPython Require Import MemoryGC InitFrame InitVar InitStorage InitApi
  GenericWorker GenericZero GenericHeader.

Local Open Scope Z_scope.

Lemma generic_body_bounds l n :
  generic_fits c_target l n ->
  (header_bytes (shape l n) ≤ length (zero_array (body c_target l n)))%nat ∧
  0 ≤ body c_target l n ≤ max_int i64.
Proof.
  intros Hfit. destruct (generic_capacity _ _ _ Hfit) as (Hhead & Hmin & Hbody & Hmax).
  destruct Hfit as [(_ & _ & Hitem & _) _].
  have Hhead' : 16 ≤ header c_target (shape l n).
  { rewrite /header. by destruct (shape l n). }
  change (ObjectInit.total c_target l n ≤ max_int i64) in Hmax.
  rewrite /extent in Hhead Hmin. rewrite /header_bytes /zero_array length_replicate. split; lia.
Qed.

Section Install.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : init_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable fresh : loc -> O -> O -> instance_layout -> option Z -> val -> iProp Σ.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Local Notation result := (alloc_postcondition c_target m runtime receiver NULL_loc fresh zero_byte).

  (* The private worker has already checked the allocation and zeroed
     every byte. It calls one of the two private initializers directly. *)
  Lemma wp_selected_init d h p i cls w l n :
    val_to_Z i i64 = Some n -> p ≠ NULL_loc ->
    layout_at m w cls l -> raw_ok m w cls -> generic_fits c_target l n -> unprefixed l ->
    variable_entries (generic_init d) -∗ init_access m runtime receiver fresh token (generic_init d) -∗
    receiver h cls -∗ runtime w None -∗
    owned_block (aligned_ticket token) ObjectDomain p (zero_array (body c_target l n)) -∗
    WP selected_init d h p i l n {{ _, result h cls w l n p }}.
  Proof.
    iIntros (Hi Hnz Hl Hraw Hfits Hplain) "Hentries #Haccess Hh Hw Hblock".
    set a := shape_argument l i n.
    have Ha : has_count a by rewrite /a /shape_argument; destruct (itemsize l =? 0).
    have Hcount : item_count a = shape l n by apply shape_count.
    iAssert (init_entries (generic_init d) a) with "[Hentries]" as "Hinit".
    { rewrite /init_entries. iDestruct "Hentries" as "[Hfixed Hvar]".
      iFrame "Hfixed". by destruct a. }
    iDestruct (open_instance _ p (shape l n) _ (proj1 (generic_body_bounds l n Hfits))
      with "Hblock") as "[Hblank Hbytes]".
    iEval (rewrite -Hcount) in "Hblank".
    iDestruct ("Haccess" $! h cls w l (shape l n) with "[] Hh Hw")
      as (refs) "(Hcount & Htrace & Hinstall)".
    { iPureIntro. split; [done|]. split; first done. by apply plain_generic. }
    iPoseProof (wp_init_worker _ _ _ _ _ Ha with "Hinit Hblank Hcount Htrace") as "Hcall".
    iApply wp_fupd. iApply (wp_wand with "Hcall"). iIntros (u) "(Hheader & Hcount & Htrace)".
    iEval (rewrite Hcount) in "Hheader".
    iMod ("Hinstall" with "Hcount Htrace Hheader Hbytes") as "[Hh H]".
    iDestruct "H" as (x after Hstep) "[Hfresh Hw]". iModIntro.
    iFrame "Hh". iExists (Returned x), after. iSplit; first done. by iFrame.
  Qed.
End Install.
