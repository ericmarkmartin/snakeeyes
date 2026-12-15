From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CPython Require Import ReferenceCounts ReservePool ListRuntime ListRows SizeDispatch.
From SnakeEyes.Runtime Require Import Mutation.
From SnakeEyes.CAPI Require Import Binary.
From SnakeEyes.CPython Require Import ListAppend ListCounts ListSlots ListAllocation.

Section Linked.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Variable effects : sequence_effects Id loc.

  (* A call to PyList_Append(x, x) with known spare capacity.
     The active array, reference count and object graph change together.
     The retained root and the new list edge serve different purposes. *)
  Lemma wp_reappend api env x w header items :
    payloads w !! x = Some (header, Published ListPayload items) ->
    (∀ base cap, list_slots token base (ptr <$> items) cap -∗
       ⌜(Z.of_nat (length items) < cap)%Z⌝) ->
    append_entries env api -∗ runtime w None -∗
    WP call_pair api (ptr x) (ptr x) {{ v,
      let after := put_payload w x header (Published ListPayload (items ++ [x])) in
      ⌜val_to_Z v i32 = Some 0%Z⌝ ∗
      ⌜append_call (storage_arrays effects) x items w x (Returned tt) after⌝ ∗
      runtime after None }}.
  Proof.
    iIntros (Hrow Hspare) "Hentries Hw".
    iDestruct "Hw" as (roots pool Hresident) "(Hseq & Hcounts & Hupper & Hrows & Hpool)".
    have Hitems : storage_contents ListPayload w x = Some items.
    { by rewrite /storage_contents Hrow /= initialized_full. }
    iDestruct (open_list_row _ _ _ _ _ _ _ Hitems with "Hrows")
      as (h Hh) "(Hpub & Hentry & Hrest)".
    rewrite Hrow in Hh. injection Hh as <-.
    iAssert (⌜object_at (sequence_heap w) x (list_record header items)⌝)%I as %Hx.
    { iDestruct "Hseq" as "(%Hconsistent & _)". iPureIntro. by apply Hconsistent. }
    have Hlive : live (sequence_heap w) x by eexists.
    iDestruct "Hentry" as (base cap flags Hflag)
      "(Htype & Hflags & (Hn & Hcap & Hitems) & Hslots)".
    iDestruct (Hspare with "Hslots") as %Hroom.
    iDestruct (open_append_count _ _ _ _ _ Hlive with "Hcounts Hupper")
      as (k Hk) "(Hlo & Hhi & _ & Hrestore)".
    iDestruct (list_slots_next _ _ _ _ (ptr x) with "Hslots") as "[Hslot Hclose]".
    { by rewrite length_fmap. }
    iEval (rewrite length_fmap) in "Hslot Hclose".
    iPoseProof (wp_PyList_Append_spare_exact env api (ptr x)
      (ptr (sequence_class header)) flags (ptr x) k (length items) cap base Hflag
      ltac:(lia) with "Hentries Htype Hflags Hlo Hn Hcap Hitems Hslot") as "H".
    iApply wp_fupd. iApply (wp_wand with "H"). iIntros (v)
      "(-> & Htype & Hflags & Hlo & Hn & Hcap & Hitems & Hslot)".
    iDestruct ("Hclose" with "Hslot") as "Hslots".
    iDestruct ("Hrestore" with "Hlo Hhi") as "[Hcounts Hupper]".
    iDestruct (transfer_append _ _ _ _ _ _ _ _ Hx with "Hcounts Hupper") as "[Hcounts Hupper]".
    iMod (append_edge _ _ effects _ _ _ _ _ _ Hlive with "Hseq Hpub") as "(Hseq & Hpub & %Happend)".
    iAssert (stored_list token ptr x header (items ++ [x])) with
      "[Htype Hflags Hn Hcap Hitems Hslots]" as "Hentry".
    { iExists base, cap, flags. rewrite fmap_app length_app Nat2Z.inj_add. by iFrame. }
    iPoseProof (update_list_row with "Hpub Hentry Hrest") as "Hrows".
    iModIntro. iSplit; first done. iSplit; first done.
    iExists roots, pool. iSplit; first by iPureIntro; apply residents_put.
    by iFrame.
  Qed.
End Linked.
