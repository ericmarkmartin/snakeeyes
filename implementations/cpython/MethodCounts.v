From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Methods.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts CountedIdentity ReleaseCode Release
  MethodDispatch MethodLookupModel.

Section Counts.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id} {A E : Type}.
  Local Notation heap := (object_heap Id).
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : heap -> Id -> nat.
  Variable state : heap -> option E -> iProp Σ.
  Variable methods : method_model heap Id A E.
  Local Notation runtime := (release_runtime γ ptr outside state).
  Local Notation owned := (counted_owned γ ptr).

  (* The target owns the callable. If self is prepended, the caller's
     receiver resource covers it throughout the call. *)
  Definition counted_method_target p (target : method_target Id) : iProp Σ :=
    owned p (method_function target).

  Lemma counted_transfer_descriptor :
    ⊢ transfer_descriptor owned counted_method_target.
  Proof. iIntros "!>" (r d target <-) "$". Qed.

  Lemma counted_target_live :
    ⊢ □ ∀ fn target h, counted_method_target fn target -∗ runtime h None -∗ loc_in_bounds fn 0.
  Proof.
    iIntros "!>" (fn target h) "[-> Hroot] Hw".
    iDestruct "Hw" as (roots) "(Hstore & Hcounts & _)".
    iDestruct (root_live with "Hstore Hroot") as %Hlive.
    by iDestruct (counted_alive _ _ _ _ _ Hlive with "Hcounts") as "[$ _]".
  Qed.

  Variable finalize : Id -> option E -> heap -> heap -> Prop.

  Lemma counted_drop_method dec dealloc check :
    (forall target err h after, released outside finalize (method_function target) err h after ->
      drop_target methods target err h after) ->
    fntbl_entry dec (impl_Py_DECREF dealloc check) -∗
    fntbl_entry check impl_snakeeyes_immortal_bit -∗
    deallocate_last γ ptr outside state finalize dealloc -∗
    drop_target_spec methods runtime counted_method_target dec.
  Proof.
    iIntros (Hrelease) "#Hdec #Htest #Hfree !>". iIntros (p target h err) "Ht Hw".
    iPoseProof (counted_release_one γ ptr outside state finalize dealloc p
      (method_function target) h err with "[] Ht Hw") as "Hcount".
    { iIntros (roots d). by iApply "Hfree". }
    iPoseProof (release_nonnull with "Hdec Htest Hcount") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "Hpost".
    iDestruct "Hpost" as (after Hdrop) "Hw". iExists after. iFrame. by iPureIntro; apply Hrelease.
  Qed.
End Counts.
