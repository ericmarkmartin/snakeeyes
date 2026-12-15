From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Slices Length ContainerSize.
From SnakeEyes.Iris Require Import Contract ReuseInput.
From SnakeEyes.CAPI Require Import Indexed Array Slices Reference ContainerSize.
From SnakeEyes.Palladium Require Import Language ReturnObject ListPop NamedTrace.
From SnakeEyes.Examples.ListPop Require Import Code Operation Calls Method Proof.

Section Shared.
  Context `{!refinedcG Σ} {W Id Slot F : Type}.
  Variable base : runtime_model W Id Slot F.
  Variable model : slice_model W Id Id.
  Variable release : Id -> option Id -> W -> W -> Prop.
  Variable runtime : W -> option Id -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Local Notation method := (pop_method base model release).

  (* The C reference and its runtime resources are retained alongside
     a matching execution of the named method in the same world. *)
  Definition method_post p x w n v : iProp Σ :=
    (receiver p x ∗ ∃ out after steps,
      ⌜update_run method n n x w steps (result_status out)
        ((after,result_channel out),pending_error out)⌝ ∗
      new_ref_result runtime owned out after v)%I.

  Lemma pop_post_method p x w n items v :
    contents (arrays model) ListPayload w x = Some items ->
    pop_post model release runtime receiver owned p x w (pop_index (length items) n) v ⊣⊢
    method_post p x w n v.
  Proof.
    intros Hitems. iSplit.
    - iIntros "[$ H]". iDestruct "H" as (out after Hout) "Href".
      apply (pop_method_exact base model release x n w items Hitems) in Hout as [steps Hrun].
      iExists out, after, steps. by iFrame.
    - iIntros "[$ H]". iDestruct "H" as (out after steps Hrun) "Href".
      iExists out, after. iFrame. iPureIntro.
      by apply (pop_method_exact base model release x n w items Hitems); exists steps.
  Qed.

  Variable live : W -> Id -> Prop.
  Variable address : W -> Id -> loc.
  Variable view : container_view W Id (max_int ssize_t).

  Theorem wp_list_pop_method client get splice size dec p iv n x items w len :
    val_to_Z iv ssize_t = Some n ->
    contents (arrays model) ListPayload w x = Some items ->
    view ListItems w x = Some len -> length_Z len = Z.of_nat (length items) ->
    fntbl_entry client (impl_client_list_pop get splice size dec) -∗
    container_size_spec view runtime receiver ListItems size -∗
    array_read_spec (arrays model) runtime receiver owned live address ListStrong get -∗
    slice_set_spec model runtime receiver true splice -∗ decref_spec runtime owned release dec -∗
    owned_test owned wp_if_precond -∗ receiver p x -∗ runtime w None -∗
    WP call_index client p iv {{ method_post p x w n }}.
  Proof.
    iIntros (Hi Hitems Hview Hlen) "Hfn Hsize Hget Hsplice Hdec Htestable Hp Hw".
    iPoseProof (wp_list_pop model release runtime receiver owned live address view
      client get splice size dec p iv n x items w len Hi Hitems Hview Hlen
      with "Hfn Hsize Hget Hsplice Hdec Htestable Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "Hpost".
    by iApply (pop_post_method p x w n items v Hitems with "Hpost").
  Qed.
End Shared.
