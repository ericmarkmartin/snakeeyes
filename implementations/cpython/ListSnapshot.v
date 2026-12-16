From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Construction Result Collections SequenceStorage SequenceProducts
  Effects TemporaryKey SnapshotIndex.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Reference Binding Array Indexed WithTemporary TemporaryIndex.
From SnakeEyes.CPython Require Import ReservePool ReferenceCounts ReleaseCounts
  ListRows ListRuntime Increment ListExtendTemporary ListExtendAccess ListCollectModel
  ListCollectEmpty ListCollectResult ListCollectApi ListCollectClients ListSetRelease GCAlloc
  ReleaseCode Immortal Release CountedIdentity.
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
  Local Notation alive := (λ w, live (sequence_heap w)).
  Local Notation address := (λ (_ : sequence_world Id) x, ptr x).
  Local Notation post := (array_read_post table runtime receiver owned alive address ListStrong).

  Definition public_release api : iProp Σ :=
    (∃ xdec, fntbl_entry api (impl_Py_DecRef xdec) ∗
      list_release_entries token γ η ptr outside resident reserve effects xdec)%I.

  Lemma wp_public_release api :
    (∀ x w, on_item_release effects x w w) -> public_release api -∗
    decref_spec runtime owned release api.
  Proof.
    iIntros (Hsame) "Hcode". iDestruct "Hcode" as (xdec) "[Hapi Hx]".
    iDestruct "Hx" as (dec dealloc check) "(Hxdec & Hdec & Htest & Hfree)".
    iApply (wp_Py_DecRef with "Hapi Hxdec Hdec Htest [Hfree]").
    by iApply (list_release_counts with "Hfree").
  Qed.

  Lemma snapshot_values w x ys :
    contents table ListPayload (copied effects w ListPayload x ys) x = Some ys.
  Proof. by rewrite /= /storage_contents /copied /put_payload /= lookup_insert_eq /= initialized_full. Qed.

  (* A resident root may have no owned count. Freshness of this particular
     result rules that case out, so a read must return its temporary root. *)
  Lemma wp_snapshot_drop x y i w mid ys drop r :
    ¬ resident x -> collect_call model SequenceList y w (Returned x) mid ->
    contents table ListPayload mid x = Some ys ->
    decref_spec runtime owned release drop -∗ post (ptr x) ys x mid i r -∗
    ⌜∃ value, pointer_value r value⌝ ∗
      WP Call (Val drop) [Val (val_of_loc (ptr x))] {{ _,
        object_post runtime owned (snapshot_at model release y i w) r }}.
  Proof.
    iIntros (Hnr Hstep Hrow) "#Hrelease [[_ [Hx|%Hr]] Hread]"; last contradiction.
    iDestruct "Hread" as (out after Hread) "Hread".
    destruct (encode_result (@Some Id) None out) as [item err] eqn:Henc.
    iDestruct "Hread" as "(_ & Hresult & Hw)".
    iSplit.
    { destruct item as [z|].
      - iDestruct "Hresult" as (h Hv) "_". by iPureIntro; exists (Some h).
      - iDestruct "Hresult" as %Hv. by iPureIntro; exists None. }
    iDestruct (list_root_optional with "Hx Hw") as "[Htemp Hw]".
    iSpecialize ("Hrelease" with "Htemp Hw").
    iApply (wp_wand with "Hrelease"). iIntros (v) "Hlast".
    iDestruct "Hlast" as (last Hlast) "Hw". iExists out, last. iSplit.
    - iPureIntro. exists (Returned x), mid. split; first done.
      exists after. split; first by exists ys. by destruct out; injection Henc as <- <-.
    - rewrite /new_ref_result Henc. by iFrame.
  Qed.

  Definition snapshot_read get iv i w ys : iProp Σ :=
    (∀ x, ⌜new_list_at effects w x⌝ -∗ receiver (ptr x) x -∗
      runtime (copied effects w ListPayload x ys) None -∗
      WP call_index get (ptr x) iv {{ post (ptr x) ys x (copied effects w ListPayload x ys) i }})%I.

  Lemma wp_client_snapshot_once c client api get drop none is_list p iv i w y hy ys :
    val_to_Z iv ssize_t = Some i ->
    collection_layout ptr effects c -> live (sequence_heap w) none ->
    payloads w !! y = Some (hy, Published (extension_family is_list) ys) ->
    sequence_class hy = family_class effects (extension_family is_list) ->
    (∀ err after, on_build_error effects AllocationFailed w err after -> incomplete_lists after) ->
    (∀ z before, on_item_release effects z before before) ->
    (resident y -> (0 < outside y)%nat) ->
    fntbl_entry client (impl_client_snapshot_at get api drop) -∗
    code c api none is_list -∗ snapshot_read get iv i w ys -∗ public_release drop -∗
    receiver p y -∗ extra is_list y hy ys -∗ low_count (ptr none) (max_int u32) -∗ runtime w None -∗
    WP call_index client p iv {{ r, extra is_list y hy ys ∗ low_count (ptr none) (max_int u32) ∗
      receiver p y ∗ object_post runtime owned (snapshot_at model release y i w) r }}.
  Proof.
    iIntros (Hi Hlayout Hnone Hy Hclass Hclean Hsame Hprotected)
      "Hclient Hcode Hget Hdrop Hp Hextra Hnone Hw".
    iApply (wp_index_temporary client api get drop p iv i _ Hi with "Hclient").
    iAssert (⌜residents_live resident w⌝)%I as %Hres.
    { by iDestruct "Hw" as (roots pool ?) "_". }
    iPoseProof (wp_sequence_list_call token γ η ptr outside resident reserve effects base
      c api none is_list p w y hy ys Hlayout Hnone Hy Hclass Hclean Hsame Hprotected
      with "Hcode Hp Hextra Hnone Hw") as "Hstart".
    iApply (wp_wand with "Hstart"). iIntros (v) "(Hextra & Hnone & Hp & Hresult)".
    iDestruct "Hresult" as (out mid Hstep) "Hresult". destruct out as [x|err]; last first.
    { iDestruct "Hresult" as "[%Hv Hw]". iLeft. iSplit; first done.
      iIntros (z Hz). iFrame "Hextra Hnone Hp". iExists (Raised err), mid.
      iSplit; first by iPureIntro; exists (Raised err), mid.
      by iFrame. }
    pose proof (proj1 (list_conversion effects base _ _ _ _ _ _ _ Hy Hclass) Hstep) as Hnew.
    destruct Hnew as [Hnew ->].
    have Hnr : ¬ resident x.
    { intros Hr. destruct (Hres x Hr) as [d Hd]. destruct Hnew as [Hfresh _].
      by rewrite /object_at Hfresh in Hd. }
    iDestruct "Hresult" as "[Hitem Hw]".
    iDestruct "Hitem" as (h [Hv Hnz]) "[-> Hx]".
    have -> := malloc_live_result _ _ Hv ltac:(intros Heq; apply Hnz; by rewrite Heq).
    iAssert (loc_in_bounds (ptr x) 0) as "#Hbounds".
    { iDestruct "Hw" as (roots pool _) "(Hseq & Hcounts & _)".
      iDestruct (sequence_root_live with "Hseq Hx") as %Hlive.
      by iDestruct (counted_alive _ _ _ _ _ Hlive with "Hcounts") as "[$ _]". }
    iRight. iExists (ptr x). iSplit; first by iPureIntro; split; [apply val_to_of_loc|].
    iSplitR; first by iApply wp_if_precond_alloc.
    iSpecialize ("Hget" $! x Hnew with "[Hx] Hw").
    { iSplit; first done. by iLeft. }
    iPoseProof (wp_public_release drop Hsame with "Hdrop") as "Hdrop".
    iApply (wp_wand with "Hget"). iIntros (r) "Hr".
    iDestruct (wp_snapshot_drop x y i w _ ys drop r Hnr Hstep (snapshot_values w x ys)
      with "Hdrop Hr") as "[$ Hfinish]".
    iApply (wp_wand with "Hfinish"). iIntros (z) "$". by iFrame.
  Qed.
End Clients.
