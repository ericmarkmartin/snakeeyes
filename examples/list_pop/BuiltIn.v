From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CPython Require Import ReferenceCounts ReservePool ListRuntime ListRows SizeDispatch.
From SnakeEyes.Examples.ListPop Require Import Code ReadBounds Linked Protected DeleteTail
  UseResult SelfMeasurement Observation.
From SnakeEyes.Runtime Require Import Length Effects ContainerSize.
Require SnakeEyes.Runtime.GraphTuple.
From SnakeEyes.CPython Require Import ListSizeApi ListLength BuiltinLength.
From SnakeEyes.CAPI Require Import Indexed Size.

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
  Local Notation receiver := (list_handle γ ptr resident).

  Local Notation owned := (tested_reference γ ptr).
  Definition builtin_list (_ : addr) (y : Id) :
      effect (sequence_world Id) (length_value (max_int ssize_t)) loc :=
    builtin_action list_size_view ListItems y.

  (* The selected object can be the receiver or an independent result.
     A class test on the result in the current world justifies using the
     builtin slot, provided its actual function table entry is supplied. *)
  Lemma measure_stored env helpers size table fn class first w :
    (∀ y mid, first w (Returned y) mid ->
      ∃ header items, payloads mid !! y = Some (header, Published ListPayload items) ∧
        sequence_class header = class) ->
    list_length_entries env helpers size fn -∗ methods SeqMethods (ptr class) table -∗
    method SeqMethods table (Some fn) -∗
    measure_on runtime owned (class_slot class fn) no_missing builtin_list first w size.
  Proof.
    iIntros (Hreachable) "Hentries Hmethods Hmethod". iIntros (p y mid Hfirst) "Hp Hw".
    destruct (Hreachable _ _ Hfirst) as (header & items & Hrow & <-).
    iDestruct "Hp" as "[[%Hp Hroot] Hbounds]". subst p.
    have Hcontents : storage_contents ListPayload mid y = Some items.
    { by rewrite /storage_contents Hrow /= initialized_full. }
    iDestruct (list_size_represented _ _ _ _ _ _ _ _ _ _ _ Hcontents with "Hw")
      as %(n & Hview & Hlen).
    iDestruct (observe_row _ _ _ _ _ _ _ _ _ _ _ _ Hrow with "Hw")
      as (pool) "(Hlist & Hreserve & Hclose)".
    iPoseProof (read_stored_size token ptr env helpers size fn table y header items
      with "Hentries") as "#Hread".
    iApply ("Hread" with "[$Hlist $Hmethods $Hmethod]").
    iIntros (v Hv) "(Hlist & _)".
    iExists (length_Z n), None, mid. iSplit; first by rewrite Hlen.
    iSplit.
    { iPureIntro. exists (Returned n). split; last done.
      eapply Dispatch with fn; first by rewrite /class_slot Hrow decide_True.
      by exists n. }
    iSplitL "Hroot Hbounds"; first by iFrame.
    by iApply ("Hclose" with "Hlist Hreserve").
  Qed.

  Variable effects : sequence_effects Id loc.
  Variable x a b : Id.
  Variable header : sequence_header Id.
  Variable w : sequence_world Id.
  Local Notation short := (shortened x a b header w).
  Local Notation release :=
    (λ y (_ : option loc), on_item_release (protected_effects outside effects) y).
  Local Notation first := (pop_self x a b header w).
  Local Notation selected fn := (class_slot (sequence_class header) fn).

  Lemma two_items :
    ∃ n, list_size_view ListItems short x = Some n ∧ length_Z n = 2%Z.
  Proof.
    rewrite /list_size_view shortened_items /= /GraphTuple.checked_count.
    destruct (decide _) as [Hbound|Hbad]; first by eexists.
    exfalso. apply Hbad. done.
  Qed.

  Definition committed_size p v : iProp Σ :=
    (receiver p x ∗ ⌜val_to_Z v ssize_t = Some 2%Z⌝ ∗
      observed_row token γ η ptr outside resident reserve short x header [a;b] None)%I.

  Lemma size_after_commit fn p v :
    (0 < outside x)%nat ->
    receiver p x -∗
    measured_post runtime release (selected fn) no_missing builtin_list first w v -∗
    committed_size p v.
  Proof.
    iIntros (Hprotected) "Hp H".
    iDestruct (selected_result token γ η ptr outside resident reserve effects
      x a b header w fn builtin_list v Hprotected with "H")
      as (out after Hv [n [Hview [-> ->]]]) "Hw".
    destruct two_items as (k & Hk & Hlen). rewrite Hk in Hview. injection Hview as <-.
    iFrame "Hp". iSplit; first by rewrite -Hlen.
    by iApply changed_row.
  Qed.

  (* Exactly the same generated caller and deletion as in the rejecting
     case, now with CPython's list_length in the sequence table. *)
  Theorem wp_committed_size client pop get splice size measure dec env helpers table fn p iv :
    (0 < outside x)%nat -> (∀ y s, on_item_release effects y s s) ->
    val_to_Z iv ssize_t = Some (-1)%Z ->
    payloads w !! x = Some (header, Published ListPayload [a;b;x]) ->
    fntbl_entry client (impl_client_list_pop_length measure dec pop) -∗
    fntbl_entry pop (impl_client_list_pop get splice size dec) -∗
    pop_reads token γ η ptr outside resident reserve effects get size 2 -∗
    pop_cleanup token γ η ptr outside resident reserve effects dec -∗
    delete_tail runtime receiver splice x a b header w -∗
    list_length_entries env helpers measure fn -∗
    methods SeqMethods (ptr (sequence_class header)) table -∗
    method SeqMethods table (Some fn) -∗
    receiver p x -∗ runtime w None -∗
    WP call_index client p iv {{ committed_size p }}.
  Proof.
    iIntros (Hprotect Hsame Hi Hrow)
      "Hclient Hpop Hread Hcleanup Hslice Hentries Hmethods Hmethod Hp Hw".
    iPoseProof (measure_stored env helpers measure table fn (sequence_class header) first w
      with "Hentries Hmethods Hmethod") as "Hmeasure".
    { intros y mid (_ & [= ->] & ->). exists header, [a;b].
      by rewrite /shortened /put_payload /= lookup_insert decide_True. }
    iPoseProof (wp_self_measurement token γ η ptr outside resident reserve effects
      x a b header w fn builtin_list client pop get splice size measure dec p iv
      Hsame Hi Hrow with "Hclient Hpop Hread Hcleanup Hslice Hmeasure Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[Hp H]".
    by iApply (size_after_commit fn p v Hprotect with "Hp H").
  Qed.
End Linked.
