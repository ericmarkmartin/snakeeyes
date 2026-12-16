From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Construction SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Binary.
From SnakeEyes.CPython Require Import ReservePool ReferenceCounts ReleaseCounts
  ListRows ListRuntime ListSetRelease ListRetain ListDeleteRelease Release CountedIdentity
  TruthDispatch ReferenceCode ReferenceWrappers Retain SequenceFast ListFast
  ListExtend ListExtendLocked ListExtendAccess ListExtendRows.

Local Open Scope Z_scope.

Section Temporary.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation counts := (physical_counts ptr (λ _, outside)).
  Implicit Types (w : sequence_world Id) (x y : Id) (header : sequence_header Id)
    (xs ys : list Id) (roots : gmultiset Id).

  Variable effects : sequence_effects Id loc.

  Definition extension_guard y :=
    (root γ y ∨ ⌜resident y ∧ (0 < outside y)%nat⌝)%I.

  Lemma guard_argument y :
    (resident y -> (0 < outside y)%nat) ->
    list_handle γ ptr resident (ptr y) y -∗ extension_guard y.
  Proof. iIntros (Hlive) "[_ [Hroot|%Hr]]"; [by iLeft|iRight; by iPureIntro; auto]. Qed.

  Lemma guard_handle y :
    extension_guard y -∗ list_handle γ ptr resident (ptr y) y.
  Proof.
    iIntros "Hguard". iSplit; first done. iDestruct "Hguard" as "[Hroot|%Hr]".
    - by iLeft.
    - iRight. iPureIntro. by apply Hr.
  Qed.


  Lemma wp_extension_drop dec y w err :
    guarded_decrement dec -∗ root γ y -∗ runtime w err -∗ extension_guard y -∗
    WP call_ptr dec (ptr y) {{ _, runtime w err ∗ extension_guard y }}.
  Proof.
    iIntros "Hentries Hroot Hw Hguard".
    iDestruct "Hentries" as (dealloc check) "[Hdec Hcheck]".
    iApply (release_nonnull with "Hdec Hcheck").
    iApply (guarded_can_release with "Hroot Hw"). iSplit; last done.
    iIntros (roots Hfree Hzero) "Hstore".
    iDestruct "Hguard" as "[Hkeep|%Hpositive]".
    - iDestruct (root_present with "Hstore Hkeep") as %Hy. contradiction.
    - rewrite /external_count in Hzero. lia.
  Qed.

  Local Notation extra := (extension_extra ptr).
  Local Notation outcome := (extension_outcome token γ η ptr outside resident reserve effects).

  Definition extended is_list y hy w x hx xs ys v :=
    (extension_guard y ∗ extra is_list y hy ys ∗ outcome w x hx xs ys v)%I.

  (* list_extend_lock_held releases its temporary new reference in both
     branches. A caller-owned root is sufficient, including for residents
     with no external references. *)
  Lemma extension_release dec is_list y hy w x hx xs ys v :
    guarded_decrement dec -∗ root γ y -∗ extension_guard y -∗
    extra is_list y hy ys -∗ outcome w x hx xs ys v -∗
    copied_status dec (ptr y) (extend_status (extended is_list y hy w x hx xs ys)) v.
  Proof.
    iIntros "Hdec Hroot Hguard Hextra Hout".
    iDestruct "Hout" as "[(%Hbad & Herr)|(%Hgood & Hw)]".
    - destruct Hbad as [-> Hne]. iDestruct "Herr" as (err Herr) "Hw".
      iSplit; first by iPureIntro; exists (-1).
      iPoseProof (wp_extension_drop with "Hdec Hroot Hw Hguard") as "Hrun".
      iApply (wp_wand with "Hrun"). iIntros (ignored) "[Hw Hguard]".
      iSplit; first by iPureIntro; exists (-1).
      rewrite /extended. iFrame "Hguard Hextra". iLeft. iSplit; first done.
      iExists err. by iFrame.
    - destruct Hgood as [-> Hfit]. iSplit; first by iPureIntro; exists 0.
      iPoseProof (wp_extension_drop with "Hdec Hroot Hw Hguard") as "Hrun".
      iApply (wp_wand with "Hrun"). iIntros (ignored) "[Hw Hguard]".
      iSplit; first by iPureIntro; exists 0.
      rewrite /extended. iFrame "Hguard Hextra". iRight. by iFrame.
  Qed.

  Lemma wp_extension_acquire f api msg is_list w x y hx hy xs ys :
    x ≠ y -> payloads w !! x = Some (hx, Published ListPayload xs) ->
    payloads w !! y = Some (hy, Published (extension_family is_list) ys) ->
    ptr (sequence_class hx) = sf_list f ->
    ptr (sequence_class hy) = (if is_list then sf_list f else sf_tuple f) ->
    fast_entries f api -∗ fast_retain f -∗ runtime w None -∗ extra is_list y hy ys -∗
    WP call_pair api (ptr y) msg {{ v,
      ⌜v = val_of_loc (ptr y)⌝ ∗ loc_in_bounds (ptr y) 0 ∗
      root γ y ∗ runtime w None ∗ extra is_list y hy ys }}.
  Proof.
    iIntros (Hne Hx Hy Hlist Hty) "Hapi Hnew Hw Hextra".
    iDestruct "Hnew" as (inc) "[Hnew Hinc]".
    iDestruct (open_extension token γ η ptr outside resident reserve is_list w x y hx hy xs ys
      Hne Hx Hy with "Hw Hextra") as (R _) "(_ & #Hq & #Hlist & #Hty & Hclass & HR & Hclose)".
    iAssert (loc_in_bounds (ptr y) 0) as "#Hlive".
    { by iDestruct ("Hq" with "HR") as "[$ _]". }
    iEval (rewrite Hlist) in "Hlist".
    iApply (wp_PySequence_Fast_exact f api (ptr y) msg (ptr (sequence_class hy)) R _
      with "Hapi Hty Hlist Hclass HR").
    { destruct is_list; [by left|by right]. }
    iIntros "Hclass HR". iDestruct ("Hclose" with "Hclass HR") as "[Hw Hextra]".
    iAssert (⌜live (sequence_heap w) y⌝)%I as %Hlive.
    { iDestruct "Hw" as (roots pool _) "[Hseq _]".
      iDestruct (sequence_addresses _ _ _ _ _ _ _ Hy with "Hseq") as %[? _]. done. }
    iPoseProof (list_retain_live token γ η ptr outside resident reserve y w None Hlive
      with "Hw") as "Hretain".
    iApply (wp_reference_inline _ _ _ _ _ (val_to_of_loc (ptr y)) with "Hnew").
    iApply (wp_retain with "Hinc"). iApply (can_retain_mono with "Hretain").
    iIntros "[[_ Hroot] Hw]". by iFrame "Hlive Hroot Hw Hextra".
  Qed.
End Temporary.
