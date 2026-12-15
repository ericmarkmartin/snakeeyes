From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result SequenceStorage SequenceProducts OnError.
From SnakeEyes.Iris Require Import Ownership SequenceStorage SequenceClear Contract LengthConversion.
Require SnakeEyes.Iris.ReleaseAll.
From SnakeEyes.CAPI Require Import Unary Reference Binding.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool
  ListCounts ListRows ListRuntime ListSetRelease ListDeleteCounts ListClearFrame ListClearLoop.

Section Drain.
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
  Local Notation release := (λ x (_ : option loc), on_item_release effects x).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation drop_api := (decref_spec runtime owned release).

  Definition clear_drop_binding e : binding Σ Id unit :=
    projected_binding (λ x, call_ptr (cl_xdecref e) (ptr x)) (λ _, tt).

  Lemma clear_drop_spec e :
    drop_api (cl_xdecref e) -∗
    drop_value_spec runtime (root γ) release (clear_drop_binding e).
  Proof.
    iIntros "#Hdrop !>" (y err w) "Hy Hw".
    iDestruct (list_root_optional with "Hy Hw") as "[Hy Hw]".
    by iApply ("Hdrop" with "Hy Hw").
  Qed.

  Lemma clear_binding_eq e items R :
    run (ReleaseAll.drain_binding (clear_drop_binding e)) items (λ _, R) =
    clear_drops e (ptr <$> items) R.
  Proof.
    induction items as [|x rest IH]; first done.
    rewrite fmap_cons /ReleaseAll.drain_binding /=.
    by rewrite -IH.
  Qed.

  Lemma released_items items err w after :
    release_all release items err w after -> drain_items effects items w after.
  Proof.
    revert w. induction items as [|y rest IH]; intros w.
    - intros ->. constructor.
    - intros (mid & Hy & Hrest). by eapply Dropped; [exact Hy|apply IH].
  Qed.

  (* The physical loop invokes the same sequence of calls as the
     language-independent drain binding. Keep the complete result world
     from every callback when proceeding to the next occurrence. *)
  Lemma clear_drop_run e items w err :
    drop_api (cl_xdecref e) -∗ detached_refs γ items -∗ runtime w err -∗
    clear_drops e (ptr <$> items)
      (∃ after, ⌜drain_items effects items w after⌝ ∗ runtime after err).
  Proof.
    iIntros "Hdrop Hrefs Hw".
    iPoseProof (clear_drop_spec with "Hdrop") as "#Hrelease".
    iPoseProof (ReleaseAll.run_release_all runtime (root γ) release _ items err w
      with "Hrelease Hrefs Hw") as "Hrun".
    rewrite -clear_binding_eq. iApply (run_wand with "Hrun").
    iIntros (u) "Hafter". iDestruct "Hafter" as (after Hrelease) "Hw".
    iExists after. iFrame. iPureIntro. by eapply released_items.
  Qed.
End Drain.
