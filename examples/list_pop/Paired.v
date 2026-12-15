From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Slices Length ContainerSize Objects SequenceStorage.
From SnakeEyes.Iris Require Import Contract ReuseInput.
From SnakeEyes.CAPI Require Import Indexed Array Slices Reference ContainerSize.
From SnakeEyes.Palladium Require Import Sequences ReturnObject ReturnSequences RelativeIndex
  ListPop NamedTrace.
From SnakeEyes.Examples.ListPop Require Import Code Operation Calls Proof Graph GraphExit.

Section Paired.
  Context `{!refinedcG Σ, Countable Id}.
  Local Notation world := (sequence_state Id).
  Variable model : slice_model world Id Id.
  Variable release : Id -> option Id -> world -> world -> Prop.
  Variable runtime : world -> option Id -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable present : world -> Id -> Prop.
  Variable address : world -> Id -> loc.
  Variable view : container_view world Id (max_int ssize_t).
  Variable fault : Id.
  Variable fail : bool.
  Variable slot : length_slot.
  Variable h : object_heap Id.
  Variable x : Id.
  Variable header : sequence_header Id.
  Variable items : list Id.
  Variable n : Z.
  Local Notation start := (sequence_start_with slot h x header ListPayload items).
  Local Notation method := (relative_model (max_int ssize_t) fault fail).

  Definition graph_post p v : iProp Σ :=
    (receiver p x ∗ ∃ out after steps,
      ⌜update_run method n n x start steps (result_status out)
        ((after,result_channel out),pending_error out)⌝ ∗
      ⌜observed_pop fault fail slot x header items n out after⌝ ∗
      new_ref_result runtime owned out after v)%I.

  Theorem wp_list_pop_graph client get splice size dec p iv len :
    val_to_Z iv ssize_t = Some n ->
    heap_closed h -> object_at h x (sequence_record header (Published ListPayload items)) ->
    live h fault -> direct_list model release fault fail x start header items n ->
    view ListItems start x = Some len -> length_Z len = Z.of_nat (length items) ->
    fntbl_entry client (impl_client_list_pop get splice size dec) -∗
    container_size_spec view runtime receiver ListItems size -∗
    array_read_spec (arrays model) runtime receiver owned present address ListStrong get -∗
    slice_set_spec model runtime receiver true splice -∗ decref_spec runtime owned release dec -∗
    owned_test owned wp_if_precond -∗ receiver p x -∗ runtime start None -∗
    WP call_index client p iv {{ graph_post p }}.
  Proof.
    iIntros (Hi Hclosed Hx Hfault Hmodel Hview Hlen) "Hfn Hsize Hget Hsplice Hdec Htestable Hp Hw".
    destruct (known_rows _ _ _ _ _ _ _ _ _ Hmodel) as [_ Hitems].
    iPoseProof (wp_list_pop model release runtime receiver owned present address view
      client get splice size dec p iv n x items start len Hi Hitems Hview Hlen
      with "Hfn Hsize Hget Hsplice Hdec Htestable Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hout) "Href".
    destruct (pop_graph_trace _ _ _ _ _ _ _ _ _ Hmodel (max_int ssize_t) out after Hout)
      as [steps Htrace].
    iExists out, after, steps. iFrame. iSplit; first done.
    by iPureIntro; apply (observe_graph_exit (max_int ssize_t) fault fail slot h x
      header items n steps out after).
  Qed.
End Paired.
