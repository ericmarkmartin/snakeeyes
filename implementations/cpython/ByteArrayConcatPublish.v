From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Result Codecs StringMutation.
From SnakeEyes.CAPI Require Import Indexed Reference.
From SnakeEyes.CPython Require Import GCTrackFrame NoMemoryGuard ReserveState ReservePool ReserveHeap
  ByteArrayNewReserve ByteArrayConcatReserve ByteArrayConcatModel ByteArrayConcatPrivate.

Local Open Scope Z_scope.

Section Publish.
  Context `{!refinedcG Σ, !ghost_mapG Σ nat (list byte)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable env : oom_env.
  Variable c : track_env.
  Variable pool : reserve_env.
  Variable t interp cls mt : loc.
  Variable η : gname.
  Variable source : byte -> iProp Σ.
  Local Notation heap := (reserve_heap env c pool t interp cls mt).
  Local Notation result := (ac_result token env c pool t interp cls mt).
  Local Notation owned := (ac_private token η).

  Definition ac_machine u r w err :=
    (source (ac_head w) ∗ array_inventory u r ∗ heap (ac_pool w) err ∗ ac_log η w)%I.

  (* A logical object is issued only after both copies complete. Reserve
     depletion and prior writes to the input also appear on failure. *)
  Lemma ac_publish u r xs a b w v :
    let bs := ac_image xs a b w in
    ac_log η w -∗ result u r (source (ac_final a b w)) (ac_pool w) bs bs v ==∗
      object_post (ac_machine u r) (owned u)
        (concat (ac_model interp xs) (max_int ssize_t) ByteArray (ACInput a) (ACInput b) w) v.
  Proof.
    intros bs. iIntros "Hlog (Htarget & Hinv & [[%Hv Herr]|Hok])".
    - iModIntro. iExists (Raised (selected_error interp (ac_pool w))), (ac_reject a b w).
      iSplit; first by iPureIntro; apply ac_model_failure.
      rewrite /new_ref_result /=. iSplit; first done.
      rewrite /ac_machine /ac_reject /=. by iFrame.
    - iDestruct "Hok" as (p [-> _]) "(_ & Hpool & Howner & Hdata)".
      iDestruct (copied_array_size with "Hdata") as %[Hp Hsize].
      iMod (ac_log_insert token η u p xs a b w with "Hlog Howner Hdata") as "[Hlog Hnew]".
      iModIntro. iExists (Returned (ACProduct (ac_fresh w))), (ac_accept xs a b w).
      iSplit; first by iPureIntro; apply ac_model_success.
      rewrite /new_ref_result /=. iSplitL "Hnew".
      { iExists p. iFrame "Hnew". iPureIntro. split; [apply val_to_of_loc|done]. }
      rewrite /ac_machine /ac_accept /=. by iFrame.
  Qed.
End Publish.
