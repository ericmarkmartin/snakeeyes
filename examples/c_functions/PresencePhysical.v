From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop Lookup Constants.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Unary Binary Reference Lookup.
From SnakeEyes.CPython Require Import PresenceCode Presence Immortal ReleaseCode Release
  ReferenceCounts ReleaseCounts ConstantCounts.
From SnakeEyes.Examples.Lookup Require Import Code Proof.

Module PhysicalPresence.
  Section Graph.
    Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id}.
    Context {W : Type}.
    Variable constants : constant_model W Id Id.
    Variable model : lookup_model W Id Id.
    Variable γ : object_names.
    Variable heap : W -> object_heap Id.
    Variable ptr : Id -> loc.
    Variable outside : object_heap Id -> Id -> nat.
    Variable rest : W -> option Id -> iProp Σ.
    Variable table : loc.
    Variable unicode : W -> Id -> Prop.
    Local Notation runtime := (constant_runtime constants γ heap ptr outside rest table).
    Local Notation owned := (counted_owned γ ptr).
    Local Notation release := (λ x (_ : option Id), discard_value model x).

    (* A finalizer receives the heap after withdrawing the last
       reference, all other counts and the zero count. It may use
       the interpreter's initialized constant table while reentering. *)
    Definition finalizer dealloc :=
      (□ ∀ x w roots err d, ⌜object_at (heap w) x d⌝ -∗ ⌜x ∉ roots⌝ -∗
        ⌜external_count outside (heap w) x = 0%nat⌝ -∗
        object_store γ (heap w) roots -∗
        other_counts ptr outside (heap w) roots x -∗
        initialized_table constants ptr table -∗ rest w err -∗ full_count (ptr x) 0 1 -∗
        WP call_ptr dealloc (ptr x)
          {{ _, ∃ t, ⌜discard_value model x w t⌝ ∗ runtime t err }})%I.

    Lemma protected dealloc :
      (∀ w x, (0 < outside (heap w) x)%nat) -> ⊢ finalizer dealloc.
    Proof.
      intros Houtside. iIntros "!>" (x w roots err d _ _ Hz).
      rewrite /external_count in Hz. have := Houtside w x. lia.
    Qed.

    (* A relational model allows an unchanged world for a surviving
       result. A forced last release can use wp_presence_path directly. *)
    Hypothesis survives : ∀ x w, discard_value model x w w.
    Theorem release_service dealloc :
      finalizer dealloc -∗ release_counts runtime owned release dealloc.
    Proof.
      iIntros "#Hfree !>" (p x w err _) "[-> Hroot] [Htable Hw]".
      iDestruct "Hw" as (roots) "(Hstore & Hcounts & Hupper & Hrest)".
      iApply (counted_release_cont with "Hroot Hstore Hcounts Hupper"). iSplit.
      - iIntros (d Hx Hnone Hzero) "Hstore Hothers Hz".
        by iApply ("Hfree" $! x w _ err d with "[] [] [] Hstore Hothers Htable Hrest Hz").
      - iIntros "Hstore Hcounts Hupper". iExists w. iSplit; first by iPureIntro; apply survives.
        iFrame "Htable". iExists (roots ∖ {[+ x +]}). by iFrame.
    Qed.

    Definition services kind api :=
      (∃ get drop dec dealloc test,
        fntbl_entry api (checked_body kind get drop) ∗
        optional_spec model runtime owned owned unicode kind get ∗
        fntbl_entry drop (ReleaseCode.impl_Py_XDECREF dec) ∗
        fntbl_entry dec (ReleaseCode.impl_Py_DECREF dealloc test) ∗
        fntbl_entry test impl_snakeeyes_immortal_bit ∗ finalizer dealloc)%I.

    Theorem checked kind api :
      services kind api -∗ presence_spec model runtime owned unicode kind Propagate api.
    Proof.
      iIntros "H". iDestruct "H" as (get drop dec dealloc test)
        "(Hapi & Hget & Hx & Hd & Ht & Hfree)".
      iApply (wp_presence_counted _ _ _ _ _ release (λ _ _ _ H,H)
        with "Hapi Hget Hx Hd Ht [Hfree]").
      by iApply (release_service with "Hfree").
    Qed.

    (* Both translated C clients now reach the CPython implementation,
       with the optional lookup and the last-owner callback left open. *)
    Corollary client kind entry api :
      fntbl_entry entry (presence_client kind Propagate api) -∗
      services kind api -∗ presence_spec model runtime owned unicode kind Propagate entry.
    Proof.
      iIntros "#Hclient Hservices".
      iPoseProof (checked with "Hservices") as "#Hapi".
      iIntros "!>" (p q x n w Hvalid) "Hp Hq Hw".
      by iApply (wp_presence_client model runtime owned unicode kind Propagate
        entry api p q x n w Hvalid with "Hclient Hapi Hp Hq Hw").
    Qed.
  End Graph.
End PhysicalPresence.
