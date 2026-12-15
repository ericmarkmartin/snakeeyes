From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Reference Slices.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool
  ListCounts ListRows ListRuntime ListSetRelease
  ListDeleteCounts ListDeleteRelease ListSlots ListRegion ListAllocation ListResizeCheck
  ListResizeFrame ListSliceFrame ListSliceDelete ListSliceFast ListMove.

Local Open Scope Z_scope.

Section FastDelete.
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

  (* On a guaranteed in-place shrink, the old edge becomes a root for
     the release call. The release can use any additional client state. *)
  Lemma wp_delete_fixed_with env r e api x pre y post header w n cap (R : iProp Σ) :
    fixed_blocks token (cap * 8) ->
    payloads w !! x = Some (header, Published ListPayload (pre ++ y :: post)) ->
    n = Z.of_nat (length (pre ++ y :: post)) -> 1 < n -> n * 8 ≤ max_int i64 ->
    keeps_storage cap (n-1) = true -> sl_resize e = resize_api r ->
    delete_entries e api -∗ resize_entries env r -∗
    ∀ p iv jv, ⌜val_to_Z iv ssize_t = Some (Z.of_nat (length pre))⌝ -∗
      ⌜val_to_Z jv ssize_t = Some (Z.of_nat (length pre) + 1)%Z⌝ -∗
      receiver p x -∗ runtime w None -∗
      (root γ y -∗ runtime (put_payload w x header (Published ListPayload (pre ++ post))) None -∗
        WP call_ptr (sl_xdecref e) (ptr y) {{ _, R }}) -∗
      WP slice_call api p iv jv {{ ret, ⌜val_to_Z ret i32 = Some 0⌝ ∗ receiver p x ∗ R }}.
  Proof.
    iIntros (Hfixed Hrow Hlen Hn Hlimit Hkeep Hapi) "Hentries Hresize".
    iIntros (p iv jv Hi Hj) "Hp Hw Hnext".
    iDestruct "Hw" as (roots pool Hlive) "(Hseq & Hcounts & Hupper & Hrows & Hreserve)".
    iDestruct (list_handle_live _ _ _ _ _ _ _ _ Hlive with "Hseq Hp") as %[-> _].
    have Hitems := public_contents effects _ _ _ _ _ Hrow.
    iDestruct (open_list_row _ _ _ _ _ _ _ Hitems with "Hrows") as (h Hrow')
      "(Hpub & Hentry & Hrest)".
    rewrite Hrow in Hrow'. injection Hrow' as <-.
    iDestruct "Hentry" as (base c flags Hflag) "(Htype & Hflags & Hheader & Hslots)".
    iEval (rewrite -Hlen) in "Hheader".
    iEval (rewrite fmap_app fmap_cons) in "Hslots".
    iDestruct (list_capacity_fixed _ _ _ _ _ Hfixed with "Hslots") as %Hc.
    { intros Heq. apply (f_equal (@length loc)) in Heq. rewrite length_app length_cons in Heq.
      simpl in Heq. lia. }
    have -> : c = cap by lia.
    have Hi' : val_to_Z iv i64 = Some (Z.of_nat (length (ptr <$> pre))) by rewrite length_fmap.
    have Hj' : val_to_Z jv i64 = Some (Z.of_nat (length (ptr <$> pre)) + 1)
      by rewrite length_fmap.
    have Hsize : n = Z.of_nat (length ((ptr <$> pre) ++ ptr y :: (ptr <$> post))).
    { by rewrite -fmap_cons -fmap_app length_fmap. }
    have Htail : tail_bytes (ptr <$> post) ≤ max_int i64.
    { rewrite /tail_bytes length_fmap. rewrite length_app length_cons in Hlen. lia. }
    iApply (wp_delete_keep token env r e api _ _ _ _ _ _ _ n cap _ _ _ Hflag Hi' Hj' Hsize
      ltac:(lia) Htail Hkeep Hapi with "Hentries Hresize Htype Hflags Hheader Hslots").
    iIntros "Htype Hflags Hheader Hslots". iApply fupd_wp.
    iMod (commit_deletion token γ η ptr outside resident reserve effects w x header pre y post pool
      with "[Hseq Hcounts Hupper Hpub Hrest] [Htype Hflags Hheader Hslots] Hreserve")
      as "(Hw & Hy & _)".
    { iExists roots. by iFrame. }
    { iExists base, cap, flags. rewrite fmap_app.
      replace (Z.of_nat (length (pre ++ post))) with (n-1)
        by (rewrite length_app; rewrite length_app length_cons in Hlen; lia). by iFrame. }
    iModIntro. iApply (wp_wand with "(Hnext Hy Hw)"). iIntros (v) "HR". by iFrame.
  Qed.

  (* A known allocation can rule out both resizing failure and release
     callbacks for this particular call. Neither property is assumed
     globally for arbitrary deletions. *)
  Lemma wp_delete_fixed env r e api x pre y post header w n cap :
    (0 < outside y)%nat -> fixed_blocks token (cap * 8) ->
    payloads w !! x = Some (header, Published ListPayload (pre ++ y :: post)) ->
    n = Z.of_nat (length (pre ++ y :: post)) -> 1 < n -> n * 8 ≤ max_int i64 ->
    keeps_storage cap (n-1) = true -> sl_resize e = resize_api r ->
    delete_entries e api -∗ resize_entries env r -∗ guarded_drop (sl_xdecref e) -∗
    ∀ p iv jv, ⌜val_to_Z iv ssize_t = Some (Z.of_nat (length pre))⌝ -∗
      ⌜val_to_Z jv ssize_t = Some (Z.of_nat (length pre) + 1)%Z⌝ -∗
      receiver p x -∗ runtime w None -∗
      WP slice_call api p iv jv {{ ret, ⌜val_to_Z ret i32 = Some 0⌝ ∗ receiver p x ∗
        runtime (put_payload w x header (Published ListPayload (pre ++ post))) None }}.
  Proof.
    iIntros (Hpos Hfixed Hrow Hlen Hn Hlimit Hkeep Hapi) "Hentries Hresize Hdrop".
    iIntros (p iv jv Hi Hj) "Hp Hw".
    iApply (wp_delete_fixed_with env r e api x pre y post header w n cap _
      Hfixed Hrow Hlen Hn Hlimit Hkeep Hapi with "Hentries Hresize [] [] Hp Hw"); try done.
    iIntros "Hy Hw". iApply (wp_guarded_drop with "Hdrop Hy Hw").
    rewrite /external_count. lia.
  Qed.

  Lemma wp_delete_fixed_rooted env r e api x pre y post header w n cap :
    fixed_blocks token (cap * 8) ->
    payloads w !! x = Some (header, Published ListPayload (pre ++ y :: post)) ->
    n = Z.of_nat (length (pre ++ y :: post)) -> 1 < n -> n * 8 ≤ max_int i64 ->
    keeps_storage cap (n-1) = true -> sl_resize e = resize_api r ->
    delete_entries e api -∗ resize_entries env r -∗ guarded_drop (sl_xdecref e) -∗
    ∀ p iv jv, ⌜val_to_Z iv ssize_t = Some (Z.of_nat (length pre))⌝ -∗
      ⌜val_to_Z jv ssize_t = Some (Z.of_nat (length pre) + 1)%Z⌝ -∗
      receiver p x -∗ runtime w None -∗ root γ y -∗
      WP slice_call api p iv jv {{ ret, ⌜val_to_Z ret i32 = Some 0⌝ ∗ receiver p x ∗
        runtime (put_payload w x header (Published ListPayload (pre ++ post))) None ∗ root γ y }}.
  Proof.
    iIntros (Hfixed Hrow Hlen Hn Hlimit Hkeep Hapi) "Hentries Hresize Hdrop".
    iIntros (p iv jv Hi Hj) "Hp Hw Hkeep".
    iApply (wp_delete_fixed_with env r e api x pre y post header w n cap _
      Hfixed Hrow Hlen Hn Hlimit Hkeep Hapi with "Hentries Hresize [] [] Hp Hw"); try done.
    iIntros "Hy Hw". by iApply (wp_guarded_drop_rooted with "Hdrop Hy Hw Hkeep").
  Qed.

  Theorem wp_delete_tail env r e api x a b header w :
    (0 < outside x)%nat -> fixed_blocks token 32 ->
    payloads w !! x = Some (header, Published ListPayload [a; b; x]) ->
    sl_resize e = resize_api r ->
    delete_entries e api -∗ resize_entries env r -∗ guarded_drop (sl_xdecref e) -∗
    ∀ p iv jv, ⌜val_to_Z iv ssize_t = Some 2%Z⌝ -∗ ⌜val_to_Z jv ssize_t = Some 3%Z⌝ -∗
      receiver p x -∗ runtime w None -∗
      WP Call (Val api) (Val <$> slice_set_args p iv jv NULL_loc)
        {{ ret, ⌜val_to_Z ret i32 = Some 0%Z⌝ ∗ receiver p x ∗
          runtime (put_payload w x header (Published ListPayload [a; b])) None }}.
  Proof.
    intros Hpos Hfixed Hrow Hapi.
    exact (wp_delete_fixed env r e api x [a; b] x [] header w 3 4
      Hpos Hfixed Hrow eq_refl ltac:(done) ltac:(done) eq_refl Hapi).
  Qed.
End FastDelete.
