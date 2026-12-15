From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CPython Require Import ReferenceCounts ReservePool ListRuntime ListRows SizeDispatch.
From SnakeEyes.Runtime Require Import Length Effects.
From SnakeEyes.CAPI Require Import Indexed Unary Size Reference.
From SnakeEyes.CPython Require Import NoMemoryGuard GCTrackFrame ReserveState ReserveHeap.
From SnakeEyes.Examples.ListPop Require Import Code ReadBounds DeleteTail Observation RejectedLength
  UseResult Linked Protected Rejection LastItem.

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
  Variable effects : sequence_effects Id loc.
  Variable x a b : Id.
  Variable header : sequence_header Id.
  Variable w : sequence_world Id.
  Local Notation receiver := (list_handle γ ptr resident).
  Local Notation short := (shortened x a b header w).
  Local Notation release :=
    (λ y (_ : option loc), on_item_release (protected_effects outside effects) y).
  Local Notation first := (pop_self x a b header w).
  Local Notation selected fn := (reject_lookup (sequence_class header) fn).

  Definition committed_error p v : iProp Σ :=
    (receiver p x ∗ ⌜val_to_Z v ssize_t = Some (-1)%Z⌝ ∗
      ∃ pool, observed_row token γ η ptr outside resident reserve short x header [a;b]
        (Some (selected_error interp pool)))%I.

  Lemma error_after_commit fn p v :
    (0 < outside x)%nat ->
    receiver p x -∗
    measured_post runtime release (selected fn) no_missing (reject_call interp) first w v -∗
    committed_error p v.
  Proof.
    iIntros (Hprotected) "Hp H". iDestruct "H" as (out after Hv Huse) "Hw".
    destruct Huse as (r & mid & (_ & -> & ->) & observed & Hcall & _ & Hstable).
    destruct (known_slot (reject_selected x a b header w fn) Hcall) as (pool & -> & ->).
    specialize (Hstable Hprotected). subst after.
    iFrame "Hp". iSplit; first done. iExists pool. by iApply changed_row.
  Qed.

  (* Two generated clients, the CPython size dispatcher, the selected
     generated slot, the actual reserve code and the decrement path.
     Deletion has a local success premise for exactly this position. *)
  Theorem wp_committed_error client pop get splice size measure dec env table fn p iv :
    (0 < outside x)%nat -> (∀ y s, on_item_release effects y s s) ->
    val_to_Z iv ssize_t = Some (-1)%Z ->
    payloads w !! x = Some (header, Published ListPayload [a;b;x]) ->
    fntbl_entry client (impl_client_list_pop_length measure dec pop) -∗
    fntbl_entry pop (impl_client_list_pop get splice size dec) -∗
    pop_reads token γ η ptr outside resident reserve effects get size 2 -∗
    pop_cleanup token γ η ptr outside resident reserve effects dec -∗
    delete_tail runtime receiver splice x a b header w -∗
    reject_entries o c d env measure fn -∗
    methods SeqMethods (ptr (sequence_class header)) table -∗
    method SeqMethods table (Some fn) -∗
    receiver p x -∗ runtime w None -∗
    WP call_index client p iv {{ committed_error p }}.
  Proof.
    iIntros (Hprotect Hsame Hi Hrow)
      "Hclient Hpop Hread Hcleanup Hslice Hentries Hmethods Hmethod Hp Hw".
    have Hitems : storage_contents ListPayload w x = Some [a;b;x].
    { by rewrite /storage_contents Hrow. }
    iPoseProof (wp_pop_self token γ η ptr outside resident reserve effects x a b header w
      pop get splice size dec p iv Hi Hitems with "Hpop Hread Hslice Hp Hw") as "Hpop".
    iPoseProof (protect_cleanup with "Hcleanup") as "Hcleanup".
    iPoseProof (linked_cleanup token γ η ptr outside resident reserve
      (protected_effects outside effects) dec with "Hcleanup") as "Hdec".
    { intros y s. split; first by apply Hsame. done. }
    iPoseProof (measure_rejected token γ η ptr outside resident o c d t interp cls mt
      x a b header w env table fn measure with "Hentries Hmethods Hmethod") as "Hmeasure".
    iPoseProof (wp_use_result runtime owned release (selected fn) no_missing
      (reject_call interp) first w client pop measure dec p iv _ (receiver p x) Hi
      with "Hclient Hmeasure Hdec [] Hpop") as "H".
    { by iApply test_counted. }
    iApply (wp_wand with "H"). iIntros (v) "[Hp H]".
    by iApply (error_after_commit fn p v Hprotect with "Hp H").
  Qed.
End Linked.
