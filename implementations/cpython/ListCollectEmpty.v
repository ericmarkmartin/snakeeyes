From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Construction SequenceStorage SequenceProducts.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Reference Construction Unary Memory.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool
  ListRows ListRuntime ListBuilderRows ListNewServices ListVacant ListBuilderRegister
  ListBuilderPublish ListBuilderSource ListBuilderTrack ListNewFrame ListNewStart
  ListNewObject ListNew ListNewApi GCAlloc CountedIdentity.

Local Open Scope Z_scope.

Section Empty.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Variable effects : sequence_effects Id loc.
  Local Notation rows := (builder_rows token γ η ptr).
  Local Notation runtime := (list_runtime_rows γ η ptr outside resident reserve rows).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation model := (storage_construction effects).
  Local Notation shell := (builder_shell γ η ptr).
  Local Notation building := (list_building token ptr shell).
  Local Notation receiver := (list_handle γ ptr resident).
  Local Notation registered := (list_registered token γ η ptr outside resident reserve effects).
  Local Notation public := (list_runtime token γ η ptr outside resident reserve).
  Local Notation fresh := (fresh_header effects ListPayload).

  (* At size zero PyList_New bypasses the element allocator and no
     invalid-size diagnostic or allocation rollback can be reached. *)
  Definition empty_creator api :=
    (∃ e ready, list_new_entries e api ∗ list_pool_supply model runtime ready e ∗
      list_tracking token γ η ptr outside resident reserve effects ready e)%I.

  Lemma wp_empty_creation api w :
    empty_creator api -∗ runtime w None -∗
    WP Call (Val api) [Val (i2v 0 i64)] {{ create_post model runtime building ListPayload 0 w }}.
  Proof.
    iIntros "Hcreator Hw". iDestruct "Hcreator" as (e ready) "(Hfn & Hsupply & Htrack)".
    iPoseProof (list_reserve_source with "Hsupply") as "#Hreserve".
    iPoseProof (list_track_storage with "Htrack") as "#Hruntrack".
    iApply (wp_PyList_New_at e api (i2v 0 i64) 0 _ eq_refl with "Hfn").
    iApply (list_source_mono with "(Hreserve Hw)"). iSplit.
    - iIntros "Herr". iApply (list_error_post _ _ _ _ _ 0 w _ _ (val_to_of_loc _) with "Herr").
      by right.
    - iIntros (p) "[$ Hfresh]".
      iApply (list_commit_register token model runtime ptr shell (untracked_list ready e) registered
        e w p NULL_loc 0 ltac:(lia)
        with "Hruntrack [] Hfresh []").
      + by iApply list_register_storage.
      + by iApply builder_slots_empty.
  Qed.

  Definition incomplete_lists (w : sequence_world Id) :=
    ∀ x h ss, payloads w !! x = Some (h, PrivateSlots ListPayload ss) ->
      initialized ss = None.

  Lemma public_incomplete w err : public w err -∗ ⌜incomplete_lists w⌝.
  Proof.
    iDestruct 1 as (roots pool _) "(_ & _ & _ & Hrows & _)".
    iIntros (x h ss Hx).
    by iDestruct (big_sepM_lookup _ _ _ _ Hx with "Hrows") as "%Hhole".
  Qed.

  Lemma restore_public w err :
    incomplete_lists w -> runtime w err -∗ public w err.
  Proof.
    iIntros (Hholes) "Hw".
    iDestruct "Hw" as (roots pool Hr) "(Hseq & Hcounts & Hupper & Hrows & Hreserve)".
    iExists roots, pool. iFrame. iSplit; first done.
    iApply (big_sepM_mono with "Hrows").
    intros x [header [[|] slots|[|] items]] Hx; simpl; try done.
    iIntros "_". iPureIntro. by eapply Hholes.
  Qed.

  Definition empty_result (w : sequence_world Id) (v : val) :=
    ((⌜val_to_loc v = Some NULL_loc⌝ ∗
      list_build_error model public AllocationFailed w) ∨
     (∃ x, ⌜sequence_heap w !! x = None ∧
             is_class (sequence_heap w) (family_class effects ListPayload) ∧
             v = val_of_loc (ptr x)⌝ ∗
       loc_in_bounds (ptr x) 0 ∗ root γ x ∗
       public (put_payload w x fresh (Published ListPayload [])) None))%I.

  Lemma wp_empty_public api w :
    (∀ err after, on_build_error effects AllocationFailed w err after -> incomplete_lists after) ->
    empty_creator api -∗ public w None -∗
    WP Call (Val api) [Val (i2v 0 i64)] {{ empty_result w }}.
  Proof.
    iIntros (Hclean) "Hapi Hw". iDestruct (public_incomplete with "Hw") as %Hholes.
    iPoseProof (wp_empty_creation with "Hapi [Hw]") as "Hrun".
    { by iApply (start_list_builder with "Hw"). }
    iApply wp_fupd. iApply (wp_wand with "Hrun"). iIntros (v) "Hpost".
    iDestruct "Hpost" as (p out after Hv) "(_ & %Hstep & Hpost)".
    destruct out as [x|err].
    - inversion Hstep as [? ? _ Halloc| |]; subst.
      change (begin_build effects ListPayload 0 w x after) in Halloc.
      destruct Halloc as (Hfresh & Hclass & ->).
      iDestruct "Hpost" as "(%Hnz & Hb & Hw)".
      iAssert (⌜p = ptr x⌝)%I as %->.
      { iDestruct "Hb" as "[%Heq _]". iPureIntro. by apply Heq. }
      have -> := malloc_live_result _ _ Hv ltac:(intros Heq; apply Hnz; by rewrite Heq).
      iMod (publish_list_storage token γ η ptr outside resident reserve effects
        (ptr x) x [] _ None with "Hb Hw") as (header Hpub) "[[_ Hroot] Hw]".
      { intros z h ss Hz. rewrite /put_payload /= lookup_insert_ne; last done.
        by apply Hholes. }
      destruct Hpub as [Hrow _]. rewrite /put_payload /= lookup_insert_eq in Hrow.
      injection Hrow as <-.
      iAssert (loc_in_bounds (ptr x) 0) as "#Hbounds".
      { iDestruct "Hw" as (roots pool _) "(Hseq & Hcounts & _)".
        iDestruct (sequence_root_live with "Hseq Hroot") as %Hlive.
        by iDestruct (counted_alive _ _ _ _ _ Hlive with "Hcounts") as "[$ _]". }
      iModIntro. iRight. iExists x. iFrame "Hbounds Hroot". iSplit; first done.
      by iEval (rewrite put_again) in "Hw".
    - inversion Hstep as [|? ? Hbad|? ? _ Herr]; subst; first lia.
      iDestruct "Hpost" as "[-> Hw]". iModIntro. iLeft. iSplit; first done.
      iExists err, after. iSplit; first done.
      by iApply (restore_public _ _ (Hclean _ _ Herr) with "Hw").
  Qed.
End Empty.
