From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result SequenceStorage Slices.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Reference Slices Status.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool
  ListCounts ListRows ListRuntime ListSetRelease ListDeleteCounts.

Local Open Scope Z_scope.

Lemma splice_one {A} (pre : list A) y post :
  let i := Z.of_nat (length pre) in
  let xs := pre ++ y :: post in
  splice xs i (i+1) [] = pre ++ post ∧ segment xs i (i+1) = [y].
Proof.
  intros i xs.
  have Hi : low xs i = length pre.
  { rewrite /low /xs /i length_app. lia. }
  have Hj : high xs i (i+1) = S (length pre).
  { rewrite /high Hi /low /xs /i length_app length_cons. lia. }
  rewrite /splice /segment Hi Hj /xs.
  replace (S (length pre) - length pre)%nat with 1%nat by lia.
  rewrite take_app_length -Nat.add_1_r -drop_drop !drop_app_length. done.
Qed.

Section Post.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Variable effects : sequence_effects Id loc.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation receiver := (list_handle γ ptr resident).
  Variable model : slice_model (sequence_world Id) Id loc.
  Local Notation release := (λ x (_ : option loc), on_item_release effects x).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation drop_api := (decref_spec runtime owned release).
  Local Notation postcondition := (splice_post model runtime receiver true).

  Lemma delete_error w x header items i pool err :
    resize_error model x w err w ->
    receiver (ptr x) x -∗ deletion_state token γ η ptr outside resident w x header items -∗
    stored_list token ptr x header items -∗ reserve pool (Some err) -∗
    postcondition (ptr x) x i (i+1) None w (i2v (-1) i32).
  Proof.
    iIntros (Herr) "Hp Hstate Hentry Hpool". iFrame "Hp".
    iExists (Raised err), w. iSplit.
    - iPureIntro. by apply (ResizeFailed _ _ _ _ _ _ [] w).
    - iSplit; first done. by iApply (restore_deletion with "Hstate Hentry Hpool").
  Qed.

  (* Install the shortened row before entering the release. Cleanup
     receives the world returned by the actual drop, which can include
     reentrant mutations by the finalizer. *)
  Lemma wp_delete_commit w x header pre y post pool xdec :
    let i := Z.of_nat (length pre) in
    arrays model = storage_arrays effects ->
    contents (arrays model) ListPayload w x = Some (pre ++ y :: post) ->
    (∀ z mid after, on_item_release effects z mid after -> cleanup model [z] mid after) ->
    drop_api xdec -∗ receiver (ptr x) x -∗
    deletion_state token γ η ptr outside resident w x header (pre ++ y :: post) -∗
    stored_list token ptr x header (pre ++ post) -∗ reserve pool None -∗
    WP call_ptr xdec (ptr y)
      {{ _, postcondition (ptr x) x i (i+1) None w (i2v 0 i32) }}.
  Proof.
    iIntros (i Hmodel Hitems Hcleanup) "#Hdrop Hp Hstate Hentry Hpool".
    iApply fupd_wp.
    iMod (commit_deletion token γ η ptr outside resident reserve effects w x header pre y post pool
      with "Hstate Hentry Hpool") as "(Hw & Hy & %Hcommit)".
    iDestruct (list_root_optional with "Hy Hw") as "[Hy Hw]".
    iModIntro. iPoseProof ("Hdrop" with "Hy Hw") as "Hrelease".
    iApply (wp_wand with "Hrelease"). iIntros (v) "Hafter".
    iDestruct "Hafter" as (after Hrelease) "Hw".
    iFrame "Hp". iExists (Returned tt), after. iSplit; last by iFrame.
    iPureIntro. destruct (splice_one pre y post) as [Hsplice Hsegment].
    eapply (Spliced _ _ _ _ _ _ [] w _ _ _); [done|exact Hitems| |].
    - rewrite /i Hsplice Hmodel. exact Hcommit.
    - rewrite /i Hsegment. by apply Hcleanup.
  Qed.
End Post.
