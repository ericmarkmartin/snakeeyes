From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CPython Require Import ReferenceCounts ReservePool ListRuntime ListRows SizeDispatch.
From SnakeEyes.Examples.ListPop Require Import Code ReadBounds Linked Protected DeleteTail LastItem UseResult Observation
  SelfMeasurement AppendSlot MeasuredMethod CommittedRun.
From SnakeEyes.Runtime Require Import Length Effects Mutation Slices.
From SnakeEyes.CPython Require Import ListAllocation.
From SnakeEyes.Palladium Require Import MeasuredUpdate.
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

  Variable effects : sequence_effects Id loc.
  Variable x a b : Id.
  Variable header : sequence_header Id.
  Variable w : sequence_world Id.
  Variable model : slice_model (sequence_world Id) Id loc.
  Variable fn : addr.
  Variable identify : sequence_world Id -> loc -> Id.
  Variable exception : sequence_world Id -> Id -> Prop.
  Local Notation short := (shortened x a b header w).
  Local Notation release :=
    (λ y (_ : option loc), on_item_release (protected_effects outside effects) y).
  Local Notation selected := (class_slot (sequence_class header) fn).
  Local Notation invoke := (append_seven effects).
  Local Notation machine :=
    (measured_method model release selected no_missing invoke identify exception).

  (* Ending in the initial world does not imply that no update took
     place. The method received the shorter row and re-created the edge. *)
  Definition reentrant_result p v : iProp Σ :=
    (receiver p x ∗ ⌜val_to_Z v ssize_t = Some 7%Z⌝ ∗
      ⌜storage_contents ListPayload short x = Some [a;b]⌝ ∗
      ⌜append_call (storage_arrays effects) x [a;b] short x (Returned tt) w⌝ ∗
      ⌜measurement_run machine (-1)%Z (-1)%Z x w 6 (Returned 7%Z) w⌝ ∗
      observed_row token γ η ptr outside resident reserve w x header [a;b;x] None)%I.

  Lemma record_committed_append client p iv :
    (0 < outside x)%nat -> on_item_release effects x w w ->
    payloads w !! x = Some (header, Published ListPayload [a;b;x]) ->
    arrays model = storage_arrays effects -> Slices.cleanup model [x] short short ->
    runtime w None -∗
    (runtime w None -∗ WP call_index client p iv {{ v, receiver p x ∗
      measured_post runtime release selected no_missing invoke (pop_self x a b header w) w v }}) -∗
    WP call_index client p iv {{ reentrant_result p }}.
  Proof.
    iIntros (Hprotected Hsame Hrow Hmodel Hedge) "Hw Hcall".
    iDestruct (prefix_live token γ η ptr outside resident x a b header w Hrow reserve with "Hw")
      as %Hitems.
    iAssert (⌜consistent w⌝)%I as %Hconsistent.
    { iDestruct "Hw" as (roots pool _) "((%Hc & _) & _)". done. }
    iApply (wp_wand with "(Hcall Hw)"). iIntros (v) "[$ H]".
    iDestruct (selected_result token γ η ptr outside resident reserve effects x a b header w
      fn invoke v Hprotected with "H") as (out after Hv Hcall) "Hw".
    destruct Hcall as (h & items & Hmid & Happend & Hafter & ->).
    have Hshort : payloads short !! x = Some (header, Published ListPayload [a;b]).
    { by rewrite /shortened /put_payload /= lookup_insert decide_True. }
    rewrite Hshort in Hmid. injection Hmid as <- <-.
    change (after = readded x a b header w) in Hafter.
    rewrite (restored x a b header w Hconsistent Hrow) in Hafter. subst after.
    iSplit; first done. iSplit; first by iPureIntro; apply shortened_items.
    iSplit; first done. iSplit; last by iApply observe_row.
    iPureIntro. apply (committed_run_to outside effects x a b header w model fn identify exception
      Hrow Hmodel Hedge invoke (Returned seven) w Hitems); last by apply Hsame.
    exists header, [a;b]. split; first done. split; first done. split; last done.
    symmetry. by apply restored.
  Qed.

  Theorem wp_committed_append client pop get splice size measure dec env table append appenv p iv :
    fixed_blocks token 32 ->
    (0 < outside x)%nat -> (∀ y s, on_item_release effects y s s) ->
    val_to_Z iv ssize_t = Some (-1)%Z ->
    payloads w !! x = Some (header, Published ListPayload [a;b;x]) ->
    arrays model = storage_arrays effects -> Slices.cleanup model [x] short short ->
    fntbl_entry client (impl_client_list_pop_length measure dec pop) -∗
    fntbl_entry pop (impl_client_list_pop get splice size dec) -∗
    pop_reads token γ η ptr outside resident reserve effects get size 2 -∗
    pop_cleanup token γ η ptr outside resident reserve effects dec -∗
    delete_tail runtime receiver splice x a b header w -∗
    reentrant_entries env measure fn append appenv -∗
    methods SeqMethods (ptr (sequence_class header)) table -∗
    method SeqMethods table (Some fn) -∗
    receiver p x -∗ runtime w None -∗
    WP call_index client p iv {{ reentrant_result p }}.
  Proof.
    iIntros (Hfixed Hprotected Hsame Hi Hrow Hmodel Hedge)
      "Hclient Hpop Hread Hcleanup Hslice Hentries Hmethods Hmethod Hp Hw".
    iApply (record_committed_append _ _ _ Hprotected (Hsame x w) Hrow Hmodel Hedge with "Hw").
    iIntros "Hw".
    iPoseProof (measure_append token γ η ptr outside resident reserve effects
      x a b header w env table fn measure append appenv Hfixed
      with "Hentries Hmethods Hmethod") as "Hmeasure".
    by iApply (wp_self_measurement token γ η ptr outside resident reserve effects
      x a b header w fn invoke client pop get splice size measure dec p iv
      Hsame Hi Hrow with "Hclient Hpop Hread Hcleanup Hslice Hmeasure Hp Hw").
  Qed.
End Linked.
