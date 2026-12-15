From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import GC.
From SnakeEyes.CAPI Require Import Status Unary GC.
From SnakeEyes.Examples.GC Require Import Proof.
From SnakeEyes.CPython Require Import GCLinks GCTrackFrame GCParticipation GCObserveBits
  GCObserve GCObserveApi GCTrackPublic.

Local Open Scope Z_scope.

(* The model records the status of one unfinalized object at the end
   of a generation. The remaining members and exception may be framed. *)
Definition subject_model : gc_model bool unit := {|
  header := λ b _, Some (GCBits b false);
  protocol := λ _ s ok after, ok = true ∧ after = s;
  relink := λ _ on old new, old ≠ on ∧ new = on;
  dispose := λ _ _ _, False
|}.

Lemma next_link_clear tail :
  has_layout_loc (link_address tail NextLink) (it_layout u64) ->
  Z.land tail.2 1 = 0.
Proof.
  rewrite /has_layout_loc /aligned_to caesium_config.enforce_alignment_value.
  change ((8 | tail.2 + 0) -> Z.land tail.2 (Z.ones 1) = 0).
  intros [k Hk]. rewrite Z.land_ones; last done.
  replace tail.2 with ((k * 4) * 2) by lia. by rewrite Z.mod_mul.
Qed.

Section Subject.
  Context `{!refinedcG Σ}.
  Variable p head tail : loc.

  Definition subject_cells (b : bool) : iProp Σ :=
    if b then gc_inserted head tail p else (gc_tail head tail ∗ gc_fresh p)%I.

  Lemma subject_bit field b :
    subject_cells b -∗
    ∃ k, ⌜bit_value field k = inspect field true (Some (GCBits b false))⌝ ∗
      bit_cell field p k ∗ (bit_cell field p k -∗ subject_cells b).
  Proof.
    iIntros "Hcells". destruct b.
    - iDestruct "Hcells" as "([Hhead Hnext] & Htail & Hprev)".
      destruct field.
      + iAssert (loc_in_bounds head 16) as "#Hb"; first by iDestruct "Hhead" as "[$ _]".
        iDestruct (loc_in_bounds_ptr_in_range with "Hb") as %[Hmin _].
        change (1 ≤ head.2) in Hmin.
        iExists (Pointer head). iSplit.
        { iPureIntro. change (bool_decide (head.2 ≠ 0) = true).
          apply bool_decide_eq_true. lia. }
        iFrame "Hnext". iIntros "Hnext". by iFrame.
      + iAssert (⌜Z.land tail.2 1 = 0⌝)%I with "[Htail]" as %Hmask.
        { iDestruct "Htail" as "(_ & %Hal & _)". iPureIntro. by apply next_link_clear. }
        iExists (Numeric tail.2). iSplit.
        { iPureIntro. change (bool_decide (Z.land tail.2 1 ≠ 0) = false).
          by rewrite Hmask. }
        iFrame "Hprev". iIntros "Hprev". by iFrame.
    - iDestruct "Hcells" as "[Htail [Hnext Hprev]]".
      iExists (Numeric 0). iSplit; first by destruct field.
      destruct field; [iFrame "Hnext"|iFrame "Hprev"]; iIntros "H"; by iFrame.
  Qed.

  Context {E : Type}.
  Variable e : track_env.
  Variable thread interp : loc.
  Variable rest : bool -> bool -> option E -> iProp Σ.

  Definition subject_runtime (s : gc_state bool) err :=
    (track_context e thread interp head ∗ subject_cells (payload s) ∗
     rest (enabled s) (collecting s) err)%I.

  Definition subject_receiver h (_ : unit) : iProp Σ :=
    (⌜h = p⌝ ∗ ∃ t flags, ⌜have_gc flags = true⌝ ∗ inquiry_view p t flags None)%I.

  Lemma subject_participates :
    ⊢ participation_view subject_runtime subject_model subject_receiver.
  Proof.
    iIntros "!>" (h x s err) "[-> Hobj] Hs".
    iDestruct "Hobj" as (t flags Hgc) "Hview".
    iPoseProof (gc_probe_static with "Hview") as "Hprobe".
    iApply (gc_probe_mono with "Hprobe"). iIntros (b) "[-> Hview]".
    iExists s. iFrame "Hs". iSplit; first done. iSplit; first done.
    iExists t, flags. by iFrame.
  Qed.

  Lemma subject_header field :
    ⊢ header_view subject_runtime subject_model subject_receiver field.
  Proof.
    iIntros "!>" (h x s after err _) "[-> Hobj] (Hctx & Hcells & Hrest)".
    iDestruct (subject_bit field with "Hcells") as (k Hk) "[Hcell Hclose]".
    iExists k. iSplit; first done. iFrame "Hcell". iIntros "Hcell".
    iSpecialize ("Hclose" with "Hcell"). by iFrame.
  Qed.

  Theorem wp_subject_observation field client api env test :
    fntbl_entry client (observe_client field api) -∗
    observation_entries field api env test (as_gc e) -∗
    observe_api subject_runtime subject_model subject_receiver field client.
  Proof.
    iIntros "Hclient Hentries".
    iApply (wp_observe_client with "Hclient Hentries [] []").
    - iApply subject_participates.
    - iApply subject_header.
  Qed.

  Variable traversal : iProp Σ.

  Definition subject_relinkable (_ : bool) h (_ : unit) : iProp Σ :=
    (⌜h = p⌝ ∗ traversal)%I.

  Lemma wp_subject_link_api api d :
    tracking_entries true api d (as_gc e) -∗ track_entries e (tracking_worker d) -∗
    tracking_api subject_runtime subject_model subject_relinkable true api.
  Proof.
    iIntros "#Hfn #Hworker !>" (h x [on busy old] err Hcan)
      "[-> Htraverse] (Hctx & Hcells & Hrest)".
    destruct Hcan as (bits & Hb & Hready).
    change (Some (GCBits old false) = Some bits) in Hb. injection Hb as <-.
    specialize (Hready eq_refl). change (old = false) in Hready. subst old.
    iDestruct "Hcells" as "[Htail Hfresh]".
    iPoseProof (wp_PyObject_GC_Track with "Hfn Hworker Hctx Htail Hfresh") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[Hctx Hafter]".
    iSplitL "Htraverse"; first by iFrame.
    iExists (GCState on busy true). iSplit; last by iFrame.
    iPureIntro. exists (GCBits false false), true. done.
  Qed.

  Theorem wp_subject_link client api d :
    fntbl_entry client (tracking_client true api) -∗
    tracking_entries true api d (as_gc e) -∗ track_entries e (tracking_worker d) -∗
    tracking_api subject_runtime subject_model subject_relinkable true client.
  Proof.
    iIntros "Hclient Hfn Hworker". iApply (wp_track with "Hclient").
    by iApply (wp_subject_link_api with "Hfn Hworker").
  Qed.

  (* The two calls are to the generated clients. Both the tracking
     result and the finalization bit follow from the physical links. *)
  Theorem wp_subject_link_read field link_client link_api d read_client read_api env test on busy err :
    fntbl_entry link_client (tracking_client true link_api) -∗
    tracking_entries true link_api d (as_gc e) -∗ track_entries e (tracking_worker d) -∗
    fntbl_entry read_client (observe_client field read_api) -∗
    observation_entries field read_api env test (as_gc e) -∗
    traversal -∗ subject_receiver p tt -∗ subject_runtime (GCState on busy false) err -∗
    WP call_ptr link_client p {{ _,
      WP call_ptr read_client p {{ v,
        ⌜val_to_Z v i32 = Some (if field is IsTracked then 1 else 0)⌝ ∗
        traversal ∗ subject_receiver p tt ∗ subject_runtime (GCState on busy true) err }} }}.
  Proof.
    iIntros "Hclient Hfn Hworker Hread Hentries Htraverse Hp Hs".
    iPoseProof (wp_subject_link with "Hclient Hfn Hworker") as "#Hlink".
    iPoseProof (wp_subject_observation with "Hread Hentries") as "#Hobserve".
    iSpecialize ("Hlink" $! p tt (GCState on busy false) err with "[] [$Htraverse] Hs").
    { iPureIntro. by exists (GCBits false false). }
    { by iFrame. }
    iApply (wp_wand with "Hlink"). iIntros (v) "[[_ Htraverse] H]".
    iDestruct "H" as (after Hstep) "Hs".
    have Hafter : after = GCState on busy true.
    { destruct Hstep as (bits & b & _ & _ & Hb & ->).
      change (Some (GCBits b false) = Some (GCBits true (finalized bits))) in Hb.
      by injection Hb as -> _. }
    subst after.
    iPoseProof (wp_observe_known subject_runtime subject_model subject_receiver
      field read_client p tt (GCState on busy true) err true (Some (GCBits true false))
      ltac:(done) ltac:(done) with "Hobserve Hp Hs") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "(%Hr & Hp & Hs)".
    iFrame. by destruct field.
  Qed.
End Subject.
