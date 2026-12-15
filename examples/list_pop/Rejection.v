From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CPython Require Import ReferenceCounts ReservePool ListRuntime ListRows SizeDispatch.
From SnakeEyes.Runtime Require Import Length Effects.
From SnakeEyes.CAPI Require Import Unary Size.
From SnakeEyes.CPython Require Import NoMemoryGuard GCTrackFrame ReserveState ReserveHeap.
From SnakeEyes.Examples.ListPop Require Import ReadBounds DeleteTail Observation RejectedLength UseResult SelfMeasurement.

Section Linked.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable o : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation reserve := (reserve_heap o c d t interp cls mt).
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation owned := (tested_reference γ ptr).

  (* Only queries for this class on a published list are specified.
     The selected error is determined by the physical reserve at entry. *)
  Definition reject_lookup (class : Id) := class_slot class.
  Definition no_missing (x : Id) := SelfMeasurement.no_missing x.
  Definition reject_call (_ : addr) (_ : Id) :
      effect (sequence_world Id) (length_value (max_int ssize_t)) loc :=
    λ before out after, ∃ pool, out = Raised (selected_error interp pool) ∧ after = before.

  Lemma measure_reject_on env table fn size class first start :
    (∀ y mid, first start (Returned y) mid ->
      ∃ header items, payloads mid !! y = Some (header, Published ListPayload items) ∧
        sequence_class header = class) ->
    reject_entries o c d env size fn -∗ methods SeqMethods (ptr class) table -∗
    method SeqMethods table (Some fn) -∗
    measure_on runtime owned (reject_lookup class fn) no_missing reject_call first start size.
  Proof.
    iIntros (Hreachable) "Hentries Hmethod Hfn". iIntros (p y mid Hfirst) "Hp Hw".
    destruct (Hreachable _ _ Hfirst) as (header & items & Hrow & <-).
    iDestruct "Hp" as "[[%Hp Hroot] Hbounds]". subst p.
    iDestruct (observe_row _ _ _ _ _ _ _ _ _ _ _ _ Hrow with "Hw") as (pool) "(Hlist & Hreserve & Hclose)".
    iPoseProof (observe_method with "Hmethod Hfn Hlist") as "Haccess".
    iPoseProof (wp_rejected_size with "Hentries Haccess Hreserve") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(%Hv & Hlist & Hreserve)".
    iExists (-1)%Z, (Some (selected_error interp pool)), mid.
    iSplit; first done. iSplit.
    { iPureIntro. exists (Raised (selected_error interp pool)). split; last done.
      eapply Dispatch with fn; first by rewrite /reject_lookup /class_slot Hrow decide_True.
      by exists pool. }
    iSplitL "Hroot Hbounds"; first by iFrame.
    by iApply ("Hclose" with "Hlist Hreserve").
  Qed.

  Variable x a b : Id.
  Variable header : sequence_header Id.
  Variable w : sequence_world Id.
  Local Notation short := (shortened x a b header w).

  Lemma reject_selected fn :
    reject_lookup (sequence_class header) fn short x = Some fn.
  Proof. apply shortened_slot. Qed.

  Theorem measure_rejected env table fn size :
    reject_entries o c d env size fn -∗
    methods SeqMethods (ptr (sequence_class header)) table -∗
    method SeqMethods table (Some fn) -∗
    measure_on runtime owned (reject_lookup (sequence_class header) fn) no_missing
      reject_call (pop_self x a b header w) w size.
  Proof.
    apply measure_reject_on.
    intros y mid (_ & [= ->] & ->). exists header, [a;b].
    by rewrite /shortened /put_payload /= lookup_insert decide_True.
  Qed.
End Linked.
