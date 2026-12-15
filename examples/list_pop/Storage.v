From Stdlib Require Import ZArith List.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Indexed SequenceStorage Slices.
From SnakeEyes.Palladium Require Import Sequences ListEdits ListTransfer TransferStorage
  ListPop PopRules RelativeIndex.
From SnakeEyes.Examples.ListPop Require Import Operation Graph.

(* An instance using the existing published sequence storage. Reference
   drops consume ownership but collection is deferred. The other slice
   methods and preparation of nonempty input come from a supplied model. *)
Section Deferred.
  Context `{Countable Id}.
  Local Notation world := (sequence_state Id).
  Variable base : slice_model world Id Id.
  Variable fault : Id.
  Variable fail : bool.

  Definition payload_arrays : array_model world Id Id :=
    {| contents := λ k w x, storage_contents k (storage w) x;
       index_failure := λ _ w e after, e = fault ∧ after = w;
       release_item := λ _ w after, after = w;
       commit_list := λ x xs w after, commit_items x xs (storage w) (storage after) ∧
         slots after = slots w |}.

  Definition payload_slices : slice_model world Id Id :=
    {| arrays := payload_arrays;
       new_slice := new_slice base;
       is_slice := is_slice base;
       exact_tuple := exact_tuple base;
       copy_segment := copy_segment base;
       subscript := subscript base;
       assign_slice := assign_slice base;
       prepare := prepare base;
       resize_error := λ _ w e after, fail = true ∧ e = fault ∧ after = w;
       cleanup := λ _ w after, after = w |}.

  Definition deferred_drop (_ : Id) (_ : option Id) (w after : world) := after = w.

  Variable x : Id.
  Variable w : world.
  Variable header : sequence_header Id.
  Variable items : list Id.
  Variable n : Z.
  Local Notation i := (pop_index (length items) n).
  Local Notation changed := (edit_state w x header (without_item items i)).
  Local Notation pop := (pop_effect payload_slices deferred_drop x i).
  Hypothesis Hrow : published_row header ListPayload items x w.

  Lemma direct_storage :
    direct_list payload_slices deferred_drop fault fail x w header items n.
  Proof.
    have Hentry := Hrow. rewrite /published_row in Hentry.
    constructor; try done.
    - split; first done.
      by rewrite /payload_slices /payload_arrays /= /storage_contents Hentry /= initialized_full.
    - intros [store methods] [[(h & old & Hold & _ & Hstore) Hmethods] _].
      rewrite Hentry in Hold. injection Hold as <- <-.
      simpl in Hstore, Hmethods. by subst.
  Qed.

  Lemma delete_storage :
    items_live (storage w) items ->
    list_splice payload_slices x i (i+1) None w (Returned tt) changed.
  Proof.
    intros Hlive. destruct (known_rows _ _ _ _ _ _ _ _ _ direct_storage) as [_ Hitems].
    eapply Spliced with (ys := []) (mid := w) (xs := items) (installed := changed);
      [done|done| |done].
    split.
    - split; last done. exists header, items. split; first done. split; last done.
      apply (transfer_live (storage w) items (cut_range (cut_one i)) [] Hlive).
      by intros y; rewrite elem_of_nil.
    - rewrite /payload_slices /payload_arrays /= /storage_contents /put_payload /=.
      by rewrite lookup_insert_eq /= initialized_full.
  Qed.

  (* Witness every possible exit of the abstract method with an API
     execution, including failure before deletion after a strong read. *)
  Lemma storage_can_pop out :
    items_live (storage w) items -> pop_outcome fault fail items i out ->
    pop w out (pop_after x w header items i out).
  Proof.
    intros Hlive Hout. destruct (known_rows _ _ _ _ _ _ _ _ _ direct_storage) as [_ Hitems].
    rewrite /pop_outcome /item_result in Hout.
    destruct (at_index items i) as [y|] eqn:Hy.
    - destruct Hout as [->|[Hfail ->]].
      + by eapply deleted; [exact Hitems|exact Hy|apply delete_storage].
      + eapply rolled_back with (items := items) (y := y) (mid := w); [done|done| |done].
        by eapply Slices.ResizeFailed with (ys := []) (mid := w).
    - have -> : out = Raised fault by naive_solver.
      eapply invalid_position; first exact Hitems. by constructor.
  Qed.
End Deferred.
