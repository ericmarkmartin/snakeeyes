From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CPython Require Import ReferenceCounts ReservePool ListRuntime
  SizeDispatch ListCells ListRows.
Local Open Scope Z_scope.

Section Length.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).

  (* Open precisely the two fields needed to dispatch a truth or
     size query on this list. The writable ob_size is returned to the
     runtime before calling an implementation that may resize it. *)
  Lemma borrow_length w x h xs err :
    payloads w !! x = Some (h, Published ListPayload xs) ->
    runtime w err -∗
    ⌜0 <= Z.of_nat (length xs) <= max_int ssize_t⌝ ∗
    object_type (ptr x) (ptr (sequence_class h)) ∗
    list_size_cell (ptr x) (Z.of_nat (length xs)) ∗
    (object_type (ptr x) (ptr (sequence_class h)) -∗
      list_size_cell (ptr x) (Z.of_nat (length xs)) -∗ runtime w err).
  Proof.
    iIntros (Hrow) "Hw".
    iDestruct "Hw" as (roots pool Hr) "(Hseq & Hcounts & Hupper & Hrows & Hreserve)".
    have Hitems : storage_contents ListPayload w x = Some xs.
    { by rewrite /storage_contents Hrow /= initialized_full. }
    iDestruct (open_list_row _ _ _ _ _ _ _ Hitems with "Hrows") as (hdr Hfound)
      "(Hpub & Hentry & Hrest)".
    rewrite Hrow in Hfound. injection Hfound as <-.
    iDestruct "Hentry" as (base cap flags Hflag)
      "(Hobj & Hflags & (Hn & Hcap & Hitems) & Hslots)".
    iDestruct (list_slots_succ_bound with "Hslots") as %Hbound.
    iFrame "Hobj Hn". iSplit.
    { iPureIntro. rewrite length_fmap in Hbound.
      change (max_int ssize_t) with (max_int i64). lia. }
    iIntros "Hobj Hn".
    iAssert (stored_list token ptr x h xs) with "[Hobj Hflags Hn Hcap Hitems Hslots]" as "Hentry".
    { iExists base,cap,flags. by iFrame. }
    iPoseProof (close_list_row _ _ _ _ _ _ _ _ Hrow with "Hpub Hentry Hrest") as "Hrows".
    iExists roots,pool. by iFrame.
  Qed.
End Length.
