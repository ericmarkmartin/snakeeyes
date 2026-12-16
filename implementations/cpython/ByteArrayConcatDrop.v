From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Reference.
From SnakeEyes.CPython Require Import GCTrackFrame NoMemoryGuard ReserveState ReserveHeap
  ReleaseCode ReferenceWrappers ByteArrayNewFrame ByteArrayNewHeader ByteArrayNewRelease
  ByteArrayCopyRelease ByteArrayConcatModel ByteArrayConcatPrivate ByteArrayConcatPublish.

Section Release.
  Context `{!refinedcG Σ, !ghost_mapG Σ nat (list byte)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable env : oom_env.
  Variable c : track_env.
  Variable pool : reserve_env.
  Variable t interp cls mt : loc.
  Variable η : gname.
  Variable source : byte -> iProp Σ.
  Local Notation machine := (ac_machine env c pool t interp cls mt η source).
  Local Notation owned := (ac_private token η).

  (* The registry describes the count-one products. Each non-null
     release consumes its exclusive fragment and both physical tickets.
     This also covers cleanup of the old result under a pending error. *)
  Theorem wp_ac_release u r d api :
    array_rt u = reserve_runtime pool ->
    array_drop_code u api -∗ array_release_services token (an_dec u) (array_rt u) r d -∗
    decref_spec (machine u r) (owned u) ac_release api.
  Proof.
    iIntros (Hrt) "#Hdrop #Hfree !>". iIntros (v obj w err) "Href Hw".
    destruct obj as [obj|].
    - iDestruct "Href" as (p [Hv Hnz]) "Hobj".
      destruct (val_of_to_loc _ _ Hv) as [->|[-> ->]]; last done.
      destruct obj as [a|i]; first by iExFalso; iExact "Hobj".
      iDestruct "Hw" as "(Hsource & Hclass & Hheap & Hlog)".
      iMod (ac_log_retire with "Hlog Hobj") as (bs Hlookup) "(Hlog & Howner & Hrow)".
      iPoseProof (wp_drop_copied_pending token env c pool t interp cls mt u r d api p bs
        (ac_pool w) err Hrt with "Hdrop Hfree Hclass Hheap Howner Hrow") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (ret) "[Hclass Hheap]".
      iExists (ac_retire i w). iSplit.
      { iPureIntro. split; [by exists bs|done]. }
      rewrite /ac_machine /ac_retire /=. by iFrame.
    - iDestruct "Href" as %Hv. iDestruct "Hdrop" as (xdec) "[Hapi Hxdec]".
      iApply (wp_reference_void _ _ _ _ _ Hv with "Hapi").
      iApply (wp_nullable_reference _ _ _ _ _ Hv with "Hxdec []"); first iApply wp_if_precond_null.
      rewrite decide_True; last done. iExists w. by iFrame.
  Qed.
End Release.
