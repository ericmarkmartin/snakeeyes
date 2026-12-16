From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Construction Result Collections SequenceStorage SequenceProducts
  Effects TemporaryKey SnapshotIndex.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Reference Array Indexed.
From SnakeEyes.CPython Require Import ReservePool ReferenceCounts ReleaseCounts
  ListRows ListRuntime Increment ListExtendTemporary ListExtendAccess ListCollectModel
  ListCollectEmpty ListCollectResult ListCollectApi
  IndexedCode IndexError IndexBounds IndexReadApi UnsignedIndex ListReadApi ListSnapshot.
From SnakeEyes.Examples.Collections Require Import Code.

Local Open Scope Z_scope.

Section Clients.

  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Implicit Types (w : sequence_world Id) (x y : Id) (header : sequence_header Id)
    (xs ys : list Id) (roots : gmultiset Id).

  Variable effects : sequence_effects Id loc.

  Local Notation extra := (extension_extra ptr).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation receiver := (list_handle γ ptr resident).
  Local Notation code := (collection_entries token γ η ptr outside resident reserve effects).
  Variable base : collection_model (sequence_world Id) Id loc.
  Local Notation model := (list_collection effects base).

  Local Notation release := (λ x (_ : option loc), on_item_release effects x).
  Local Notation table := (storage_arrays effects).

  Local Notation errors := (read_errors table runtime ListPayload).
  Local Notation release_code := (public_release token γ η ptr outside resident reserve effects).

  (* The original index helper covers nonnegative inputs. Signed inputs
     may instead use the verified unsigned conversion adapter. *)
  Definition snapshot_bounds env ys i : iProp Σ :=
    ((⌜0 ≤ i⌝ ∗ fntbl_entry (idx_valid env) impl_valid_index ∗
      (⌜at_index ys i = None⌝ -∗ errors env)) ∨
     (fntbl_entry (idx_valid env) impl_snakeeyes_unsigned_index ∗ errors env))%I.

  Lemma wp_snapshot_read env get iv i w ys :
    val_to_Z iv ssize_t = Some i ->
    read_entries ListStrong env get -∗ snapshot_bounds env ys i -∗
    snapshot_read token γ η ptr outside resident reserve effects get iv i w ys.
  Proof.
    iIntros (Hi) "Hget Hbounds". iIntros (x _) "Hx Hw".
    iDestruct "Hbounds" as "[(%Hpos & Hvalid & Herr)|[Hvalid Herr]]".
    - by iApply (wp_list_read_nonnegative_guarded token γ η ptr outside resident reserve effects
        ListStrong env get (ptr x) iv ys x _ i eq_refl Hi Hpos (snapshot_values effects w x ys)
        with "Hget Herr Hvalid Hx Hw").
    - iPoseProof (wp_list_read token γ η ptr outside resident reserve effects ListStrong env get
        eq_refl with "Hget Herr Hvalid") as "#Hspec".
      by iApply ("Hspec" $! _ _ _ x _ i Hi (snapshot_values effects w x ys) with "Hx Hw").
  Qed.

  Theorem wp_client_snapshot_at c env client api get drop none is_list p iv i w y hy ys :
    val_to_Z iv ssize_t = Some i ->
    collection_layout ptr effects c -> live (sequence_heap w) none ->
    payloads w !! y = Some (hy, Published (extension_family is_list) ys) ->
    sequence_class hy = family_class effects (extension_family is_list) ->
    (∀ err after, on_build_error effects AllocationFailed w err after -> incomplete_lists after) ->
    (∀ z before, on_item_release effects z before before) ->
    (resident y -> (0 < outside y)%nat) ->
    fntbl_entry client (impl_client_snapshot_at get api drop) -∗
    code c api none is_list -∗ read_entries ListStrong env get -∗ snapshot_bounds env ys i -∗ release_code drop -∗
    receiver p y -∗ extra is_list y hy ys -∗ low_count (ptr none) (max_int u32) -∗ runtime w None -∗
    WP call_index client p iv {{ r, extra is_list y hy ys ∗ low_count (ptr none) (max_int u32) ∗
      receiver p y ∗ object_post runtime owned (snapshot_at model release y i w) r }}.
  Proof.
    iIntros (Hi Hlayout Hnone Hy Hclass Hclean Hsame Hprotected)
      "Hclient Hcode Hget Hbounds Hdrop Hp Hextra Hnone Hw".
    iApply (wp_client_snapshot_once token γ η ptr outside resident reserve effects base
      c client api get drop none is_list p iv i w y hy ys Hi Hlayout Hnone Hy Hclass Hclean Hsame Hprotected
      with "Hclient Hcode [Hget Hbounds] Hdrop Hp Hextra Hnone Hw").
    by iApply (wp_snapshot_read with "Hget Hbounds").
  Qed.

  Lemma snapshot_hit y h is_list w ys i z out after :
    payloads w !! y = Some (h, Published (extension_family is_list) ys) ->
    sequence_class h = family_class effects (extension_family is_list) ->
    at_index ys i = Some z -> snapshot_at model release y i w out after ->
    match out with
    | Returned r => r = z ∧ ∃ x, new_list_at effects w x ∧
        on_item_release effects x (copied effects w ListPayload x ys) after
    | Raised err => list_materialized effects w ys (Raised err) after
    end.
  Proof.
    intros Hy Hclass Hhit (first & mid & Hstep & Hnext).
    apply (proj1 (list_conversion effects base _ _ _ _ _ _ _ Hy Hclass)) in Hstep.
    destruct first as [x|e]; last by destruct Hnext as [-> ->].
    destruct Hstep as [Hnew ->]. destruct Hnext as (last & Hread & Hdrop).
    apply (proj1 (SnapshotIndex.hit table x _ ys i z (snapshot_values effects w x ys) Hhit out last))
      in Hread as [-> ->]. split; first done. by exists x.
  Qed.

  Lemma snapshot_miss y h is_list w ys i out after :
    payloads w !! y = Some (h, Published (extension_family is_list) ys) ->
    sequence_class h = family_class effects (extension_family is_list) ->
    at_index ys i = None -> snapshot_at model release y i w out after ->
    ∃ err, out = Raised err ∧
      (list_materialized effects w ys (Raised err) after ∨
       ∃ x mid, new_list_at effects w x ∧
         index_failure table OutOfBounds (copied effects w ListPayload x ys) err mid ∧
         on_item_release effects x mid after).
  Proof.
    intros Hy Hclass Hmiss (first & mid & Hstep & Hnext).
    apply (proj1 (list_conversion effects base _ _ _ _ _ _ _ Hy Hclass)) in Hstep.
    destruct first as [x|e]; last by destruct Hnext as [-> ->]; exists e; split; [|left].
    destruct Hstep as [Hnew ->]. destruct Hnext as (last & (xs & Hxs & Hread) & Hdrop).
    change (contents table ListPayload (copied effects w ListPayload x ys) x = Some xs) in Hxs.
    rewrite snapshot_values in Hxs. injection Hxs as <-.
    inversion Hread as [|err m _ Herr]; subst; first congruence.
    exists err. split; first done. right. by exists x, last.
  Qed.

  (* Even with an in-bounds index the initial allocation can fail. No
     index-error service or unsigned conversion adapter is needed here. *)
  Theorem wp_client_snapshot_hit c env client api get drop none is_list p iv i w y hy ys z :
    val_to_Z iv ssize_t = Some i -> at_index ys i = Some z ->
    collection_layout ptr effects c -> live (sequence_heap w) none ->
    payloads w !! y = Some (hy, Published (extension_family is_list) ys) ->
    sequence_class hy = family_class effects (extension_family is_list) ->
    (∀ err after, on_build_error effects AllocationFailed w err after -> incomplete_lists after) ->
    (∀ z before, on_item_release effects z before before) ->
    (resident y -> (0 < outside y)%nat) ->
    fntbl_entry client (impl_client_snapshot_at get api drop) -∗
    code c api none is_list -∗ read_entries ListStrong env get -∗
    fntbl_entry (idx_valid env) impl_valid_index -∗ release_code drop -∗
    receiver p y -∗ extra is_list y hy ys -∗ low_count (ptr none) (max_int u32) -∗ runtime w None -∗
    WP call_index client p iv {{ r, extra is_list y hy ys ∗ low_count (ptr none) (max_int u32) ∗
      receiver p y ∗
      ((optional_ref owned (Some z) r ∗ ∃ x after, ⌜new_list_at effects w x⌝ ∗
          ⌜on_item_release effects x (copied effects w ListPayload x ys) after⌝ ∗ runtime after None) ∨
       (optional_ref owned None r ∗ ∃ err after,
          ⌜list_materialized effects w ys (Raised err) after⌝ ∗ runtime after (Some err))) }}.
  Proof.
    iIntros (Hi Hhit Hlayout Hnone Hy Hclass Hclean Hsame Hprotected)
      "Hclient Hcode Hget Hvalid Hdrop Hp Hextra Hnone Hw".
    iPoseProof (wp_client_snapshot_at c env client api get drop none is_list p iv i w y hy ys
      Hi Hlayout Hnone Hy Hclass Hclean Hsame Hprotected
      with "Hclient Hcode Hget [Hvalid] Hdrop Hp Hextra Hnone Hw") as "Hrun".
    { iLeft. iFrame. iSplit.
      - iPureIntro. rewrite /at_index in Hhit.
        destruct (i <? 0) eqn:Hpos; [discriminate|by apply Z.ltb_ge].
      - iIntros "%Hmiss". congruence. }
    iApply (wp_wand with "Hrun"). iIntros (r) "($ & $ & $ & Hresult)".
    iDestruct "Hresult" as (out after Hstep) "Hresult".
    pose proof (snapshot_hit _ _ _ _ _ _ _ _ _ Hy Hclass Hhit Hstep) as Hcases.
    destruct out as [item|err].
    - destruct Hcases as (-> & x & Hnew & Hrelease).
      iLeft. iDestruct "Hresult" as "[$ Hw]". iExists x, after. by iFrame.
    - iRight. iDestruct "Hresult" as "[$ Hw]". iExists err, after. by iFrame.
  Qed.
End Clients.
