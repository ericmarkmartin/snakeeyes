From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CPython Require Import ReferenceCounts ReservePool ListRuntime ListRows SizeDispatch.
From SnakeEyes.Examples.ListPop Require Import DeleteTail.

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

  (* Expose the actual ob_size cell, active pointer array and reserve.
     Restoring both resources closes the same runtime. Only the reserve
     and exception indicator may change while this row is on loan. *)
  Definition observed_row w x header items err : iProp Σ :=
    (∃ pool, stored_list token ptr x header items ∗ reserve pool err ∗
      ∀ pool' err', stored_list token ptr x header items -∗
        reserve pool' err' -∗ runtime w err')%I.

  Lemma observe_row w x header items err :
    payloads w !! x = Some (header, Published ListPayload items) ->
    runtime w err -∗ observed_row w x header items err.
  Proof.
    intros Hrow. iIntros "H". iDestruct "H" as (roots pool Hr)
      "(Hseq & Hcounts & Hupper & Hrows & Hreserve)".
    have Hitems : storage_contents ListPayload w x = Some items.
    { by rewrite /storage_contents Hrow /= initialized_full. }
    iDestruct (open_list_row _ _ _ _ _ _ _ Hitems with "Hrows")
      as (h Hh) "(Hpub & Hlist & Hother)".
    rewrite Hrow in Hh. injection Hh as <-.
    iExists pool. iFrame "Hlist Hreserve".
    iIntros (pool' err') "Hlist Hreserve".
    iExists roots, pool'. iFrame. iSplit; first done.
    by iApply (close_list_row _ _ _ _ _ _ _ _ Hrow with "Hpub Hlist Hother").
  Qed.

  Lemma changed_row x a b header w err :
    runtime (shortened x a b header w) err -∗
    observed_row (shortened x a b header w) x header [a;b] err.
  Proof. iApply observe_row. by rewrite /shortened /put_payload /= lookup_insert decide_True. Qed.

  Lemma observe_method x header items table fn :
    methods SeqMethods (ptr (sequence_class header)) table -∗
    method SeqMethods table (Some fn) -∗ stored_list token ptr x header items -∗
    method_access SeqMethods (ptr x) (Some fn) (stored_list token ptr x header items).
  Proof.
    iIntros "Hmethods Hfn Hlist".
    iDestruct "Hlist" as (base cap flags Hflag) "(Htype & Hflags & Hheader & Hslots)".
    iExists (ptr (sequence_class header)), table.
    iSplitL "Hmethods Hfn Htype"; first by iFrame.
    iIntros "[Htype _]". iExists base, cap, flags. by iFrame.
  Qed.
End Linked.
