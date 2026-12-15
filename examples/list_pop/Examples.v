From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Slices Length ContainerSize Objects SequenceStorage
  CheckGraph.
From SnakeEyes.Iris Require Import ReuseInput.
From SnakeEyes.CAPI Require Import Indexed Array Slices Reference ContainerSize.
From SnakeEyes.Palladium Require Import Sequences ReturnObject ReturnSafety ListPop RelativeIndex
  Examples PopExamples RelativeExamples.
From SnakeEyes.Examples.ListPop Require Import Code Graph GraphExit Paired Storage.

Local Notation world := (sequence_state nat).
Local Notation original := [4%nat;6%nat;3%nat].
Local Notation shorter := [4%nat;6%nat].
Local Notation start := (relative_start (Override 7) original).
Local Notation direct base fail := (payload_slices base 5%nat fail).

Definition list_view : container_view world nat (max_int ssize_t) :=
  λ kind w x, match kind, storage_contents ListPayload (storage w) x with
  | ListItems, Some items =>
      let n := Z.of_nat (length items) in
      match decide (0 ≤ n ≤ max_int ssize_t)%Z with
      | left H => Some (make_length n H)
      | right _ => None
      end
  | _, _ => None
  end.

Definition self_contents (w : world) items :=
  heap_closed (objects w) ∧
  object_at (objects w) 3%nat (sequence_record receiver_header (Published ListPayload items)) ∧
  slots w !! 2%nat = Some (Override 7).

(* The last item is the receiver. Its effective method returns 7 but
   the payload contains 3 entries, so a relative -1 selects position 2. *)
Section Client.
  Context `{!refinedcG Σ}.
  Variable base : slice_model world nat nat.
  Variable runtime : world -> option nat -> iProp Σ.
  Variable receiver owned : loc -> nat -> iProp Σ.
  Variable present : world -> nat -> Prop.
  Variable address : world -> nat -> loc.

  Definition self_result fail p v : iProp Σ :=
    (receiver p 3%nat ∗ ∃ after,
      (⌜self_contents after shorter⌝ ∗ optional_ref owned (Some 3%nat) v ∗ runtime after None) ∨
      (⌜fail = true ∧ self_contents after original⌝ ∗
        optional_ref owned None v ∗ runtime after (Some 5%nat)))%I.

  Theorem wp_self_pop fail client get splice size dec p :
    fntbl_entry client (impl_client_list_pop get splice size dec) -∗
    container_size_spec list_view runtime receiver ListItems size -∗
    array_read_spec (arrays (direct base fail)) runtime receiver owned present address ListStrong get -∗
    slice_set_spec (direct base fail) runtime receiver true splice -∗
    decref_spec runtime owned deferred_drop dec -∗
    owned_test owned wp_if_precond -∗ receiver p 3%nat -∗ runtime start None -∗
    WP call_index client p (i2v (-1) ssize_t) {{ self_result fail p }}.
  Proof.
    iIntros "Hfn Hsize Hget Hsplice Hdec Htestable Hp Hw".
    have Hrow : published_row receiver_header ListPayload original 3%nat start.
    { by rewrite /published_row /relative_start /= lookup_singleton_eq. }
    have Hmodel := direct_storage base 5%nat fail 3%nat start receiver_header original (-1)%Z Hrow.
    have Hview : ∃ len, list_view ListItems start 3%nat = Some len ∧ length_Z len = 3%Z.
    { rewrite /list_view /relative_start /storage_contents /= lookup_singleton_eq /=.
      by eexists. }
    destruct Hview as (len & Hsize & Hlen).
    iPoseProof (wp_list_pop_graph (direct base fail) deferred_drop runtime receiver owned
      present address list_view 5%nat fail (Override 7) (pop_heap original) 3%nat
      receiver_header original (-1)%Z client get splice size dec p (i2v (-1) ssize_t) len
      with "Hfn Hsize Hget Hsplice Hdec Htestable Hp Hw") as "H";
      [done|by apply check_closed_exact|done|by apply check_live_exact|done|done|done|].
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after steps Htrace Hstate) "Href".
    destruct Hstate as (Hclosed & Hlive & Hout & Hrow' & Hx & Hslot).
    iExists after. destruct Hout as [Hok|[Hfail Herr]]; subst out.
    - iLeft. iSplit; last done. iPureIntro. exact (conj Hclosed (conj Hx Hslot)).
    - iRight. iSplit; last done. iPureIntro. exact (conj Hfail (conj Hclosed (conj Hx Hslot))).
  Qed.
End Client.
