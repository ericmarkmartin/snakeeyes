From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Protocol IterSearch IteratorDispatch.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CPython Require Import ReferenceCounts CountedIdentity ReleaseCode Release ReleaseCounts
  Headers ThreadCounts Next NextError NextHelpers NextCounts
  IterSearchFrame IterSearchCalls.

Local Open Scope string_scope.

Section Counts.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id}.
  Context {E : Type}.
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Local Notation heap := (object_heap Id).
  Local Notation owned := (counted_owned γ ptr).

  (* Sequence, key, cursor and item can all be roots. The cursor may
     additionally carry evidence that its next slot remains callable. *)
  Variable guard : Id -> iProp Σ.
  Definition rooted_cursor p x : iProp Σ := (owned p x ∗ guard x)%I.

  Lemma counted_scan_live (rest : heap -> option E -> iProp Σ) :
    ⊢ scan_live (counted_runtime γ ptr outside rest) owned.
  Proof.
    iIntros "!>" (r x h) "[-> Hx] Hw".
    iDestruct "Hw" as (roots) "(Hstore & Hcounts & Hrest)".
    iDestruct (root_live with "Hstore Hx") as %Hlive.
    iAssert (loc_in_bounds (ptr x) 0) as "#Hbounds".
    { iDestruct (counted_alive _ _ _ _ _ Hlive with "Hcounts") as "[$ _]". }
    iFrame "Hbounds". iSplitL "Hx"; first by iFrame.
    iExists roots. by iFrame.
  Qed.

  Lemma counted_cursor_live (rest : heap -> option E -> iProp Σ) :
    ⊢ scan_live (counted_runtime γ ptr outside rest) rooted_cursor.
  Proof.
    iIntros "!>" (r x h) "[Hx Hg] Hw".
    iPoseProof (counted_scan_live rest) as "#Hlive".
    iDestruct ("Hlive" with "Hx Hw") as "(Hb & Hx & Hw)". by iFrame.
  Qed.

  Variable env : scan_symbols.
  Variable state : heap -> option E -> iProp Σ.
  Variable finalize : Id -> option E -> heap -> heap -> Prop.
  Local Notation runtime := (release_runtime γ ptr outside state).
  Local Notation release := (released outside finalize).

  Lemma counted_scan_drop dealloc check :
    fntbl_entry (sc_decref env) (impl_Py_DECREF dealloc check) -∗
    fntbl_entry check impl_snakeeyes_immortal_bit -∗
    deallocate_last γ ptr outside state finalize dealloc -∗
    scan_drop runtime env owned release.
  Proof.
    iIntros "#Hdec #Htest #Hfree !>" (p x h err) "Hroot Hw".
    iApply (release_nonnull with "Hdec Htest [Hroot Hw]").
    iApply (counted_release_one with "[] Hroot Hw").
    iIntros (roots d). by iApply "Hfree".
  Qed.

  Lemma counted_cursor_drop :
    scan_drop runtime env owned release -∗ scan_drop runtime env rooted_cursor release.
  Proof.
    iIntros "#Hdrop !>" (p x h err) "[Hroot _] Hw".
    by iApply ("Hdrop" with "Hroot Hw").
  Qed.
End Counts.

Section Fields.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id}.
  Context {E : Type}.
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable instance : E -> Id.
  Variable guard : Id -> iProp Σ.
  Local Notation heap := (object_heap Id).
  Variable methods : heap -> Id -> option addr.
  Variable stub : addr.
  Variable capabilities : heap -> Id -> capability -> bool.
  Variable it : next_symbols.
  Variable lib : support_symbols.
  Variable rest : heap -> iProp Σ.

  Local Notation runtime := (next_runtime γ ptr outside instance methods it lib rest).
  Local Notation cursor := (rooted_cursor γ ptr guard).
  Local Notation caps := (next_capabilities methods stub capabilities).
  Local Notation slot := (next_address methods stub).

  (* A root suffices to read the current class and slot. No fraction
     of the cursor's mutable object record spans the callback. *)
  Lemma rooted_next_fields : ⊢ next_fields runtime cursor caps slot.
  Proof.
    iIntros "!>" (p x h Hiter) "[[-> Hroot] Hg] Hw".
    iDestruct "Hw" as (roots)
      "(Hstore & Hcounts & Hupper & Htls & Hpending & Hheaders & Hstop & Hslots & Hrest)".
    iDestruct (root_live with "Hstore Hroot") as %[d Hx].
    iDestruct (store_closed with "Hstore") as %Hclosed.
    have [cls [bases [Hcls Hkind]]] := class_of_live _ _ _ Hclosed Hx.
    iDestruct (big_sepM_lookup_acc (class_cell ptr) h x (Some d) Hx with "Hheaders")
      as "[Htype Hclose]".
    iDestruct (big_sepM_lookup_acc (next_cell ptr methods h) h (class_id d) (Some cls) Hcls with "Hslots")
      as "[Hslot Hrestore]".
    rewrite /object_at in Hx.
    rewrite /supports /next_capabilities /next_target Hx in Hiter.
    rewrite /next_address /next_target Hx /next_cell Hkind.
    destruct (methods h (class_id d)) as [s|] eqn:Hmethod; last discriminate.
    iExists (ptr (class_id d)). iFrame "Htype Hslot". iIntros "Htype Hslot".
    iSplitL "Hroot Hg"; first by iFrame.
    iExists roots. iFrame "Hstore Hcounts Hupper Htls Hpending Hstop Hrest".
    iSplitL "Hclose Htype"; first by iApply "Hclose". by iApply "Hrestore".
  Qed.
End Fields.
