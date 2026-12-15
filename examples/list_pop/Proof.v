From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Slices Length ContainerSize.
From SnakeEyes.Iris Require Import ReuseInput.
From SnakeEyes.CAPI Require Import Indexed Array Slices Reference ContainerSize.
From SnakeEyes.Palladium Require Import ListPop.
From SnakeEyes.Examples.ListPop Require Import Code Operation Calls Normalize.

Section Client.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : slice_model W O E.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.
  Variable view : container_view W O (max_int ssize_t).

  (* Both API views must describe the same published list. A strong
     result is transferred to the caller on success. The general
     postcondition retains all cleanup effects on either error path. *)
  Theorem wp_list_pop client get splice size dec p iv n x items w len :
    val_to_Z iv ssize_t = Some n ->
    contents (arrays model) ListPayload w x = Some items ->
    view ListItems w x = Some len -> length_Z len = Z.of_nat (length items) ->
    fntbl_entry client (impl_client_list_pop get splice size dec) -∗
    container_size_spec view runtime receiver ListItems size -∗
    array_read_spec (arrays model) runtime receiver owned live address ListStrong get -∗
    slice_set_spec model runtime receiver true splice -∗ decref_spec runtime owned release dec -∗
    owned_test owned wp_if_precond -∗ receiver p x -∗ runtime w None -∗
    WP call_index client p iv {{
      pop_post model release runtime receiver owned p x w (pop_index (length items) n) }}.
  Proof.
    iIntros (Hi Hitems Hview Hlen) "Hfn Hsize Hget Hsplice Hdec Htestable Hp Hw".
    iApply (wp_pop_steps get splice size dec p _ client iv n (length items) Hi with "Hfn").
    by iApply (collect_calls model release runtime receiver owned live address view
      get splice size dec p x items n w len with "Hsize Hget Hsplice Hdec Htestable Hp Hw").
  Qed.
End Client.
