From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CPython Require Import Fields SizeDispatch Probe TruthDispatch TypeChecks
  TypeCode Subtype SubtypeFamilies ReferenceCounts ReleaseCounts CountedIdentity
  RichFrame RichModel RichTypes RichDispatchCode.

Local Open Scope string_scope.

Section Subtyping.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable slots : rich_slots W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable env : rich_symbols.
  Local Notation cls := (rd_class slots).

  (* PyType_IsSubtype reads the MRO or follows the base chain. Only
     distinct classes need to expose these fields. *)
  Lemma rich_class_entries lib :
    rd_classes slots runtime receiver -∗
    fntbl_entry (rd_type env) impl_Py_TYPE -∗
    fntbl_entry (rd_exact env) (impl_Py_IS_TYPE (rd_type env)) -∗
    fntbl_entry (rd_subtype env) (impl_PyType_IsSubtype (mro_fn lib)) -∗
    subtype_helpers lib -∗
    (□ ∀ p q x y w, ⌜same_type (cls w x) (cls w y) = false⌝ -∗
      subtype_access (object_type_addr lib) (cls w y) (cls w x)
        (rd_subclass slots w (cls w y) (cls w x)) (rd_pair runtime receiver p q x y w)) -∗
    rd_class_entries slots runtime receiver env.
  Proof.
    iIntros "$ $ $ #Hsub #Hhelpers #Hopen !>" (p q x y w Hne).
    iApply (read_subtype_from_heap with "Hhelpers Hsub"). by iApply "Hopen".
  Qed.
End Subtyping.

Section Counts.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id} {E : Type}.
  Local Notation heap := (object_heap Id).
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : heap -> Id -> nat.
  Variable state : heap -> option E -> iProp Σ.
  Variable slots : rich_slots heap Id E.
  Local Notation runtime := (release_runtime γ ptr outside state).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation cls := (rd_class slots).

  Definition rd_count_fields : iProp Σ :=
    (□ ∀ h x, ⌜live h x⌝ -∗ state h None -∗
      let field := ptr_field (cls h x) struct__typeobject "tp_richcompare"
                     (pointer (rd_lookup slots h x)) in
      object_type (ptr x) (cls h x) ∗ field ∗
      (object_type (ptr x) (cls h x) -∗ field -∗ state h None))%I.

  Lemma counted_rd_slots :
    rd_count_fields -∗ rd_slot_fields slots runtime owned.
  Proof.
    iIntros "#Hfields !>" (p x h) "[-> Hx] Hw".
    iDestruct "Hw" as (roots) "(Hstore & Hcounts & Hupper & Hstate)".
    iDestruct (root_live with "Hstore Hx") as %Hx.
    iDestruct ("Hfields" $! h x with "[] Hstate") as "($ & $ & Hclose)"; first done.
    iIntros "Hobj Hslot". iSplitL "Hx"; first by iFrame.
    iExists roots. iFrame. by iApply ("Hclose" with "Hobj Hslot").
  Qed.

  Lemma counted_rd_classes :
    (forall h x d, object_at h x d -> cls h x = ptr (class_id d)) ->
    rd_count_fields -∗ rd_classes slots runtime owned.
  Proof.
    iIntros (Hclass) "#Hfields !>". iIntros (p q x y h) "([-> Hx] & [-> Hy] & Hw)".
    iDestruct "Hw" as (roots) "(Hstore & Hcounts & Hupper & Hstate)".
    iDestruct (store_closed with "Hstore") as %Hclosed.
    iDestruct (root_live with "Hstore Hx") as %Hx.
    iDestruct (root_live with "Hstore Hy") as %Hy.
    iDestruct ("Hfields" $! h x with "[] Hstate") as "(Hobj & Hslot & Hclose)"; first done.
    destruct Hx as [dx Hx]. destruct Hy as [dy Hy].
    have Hcx := live_class _ _ (class_of_live _ _ _ Hclosed Hx).
    have Hcy := live_class _ _ (class_of_live _ _ _ Hclosed Hy).
    iExists (physical_counts ptr outside h roots). iFrame "Hobj Hcounts".
    iSplit.
    { rewrite (Hclass _ _ _ Hx). iIntros "!> Hcounts".
      by iApply (counted_alive _ _ _ _ _ Hcx with "Hcounts"). }
    iSplit.
    { rewrite (Hclass _ _ _ Hy). iIntros "!> Hcounts".
      by iApply (counted_alive _ _ _ _ _ Hcy with "Hcounts"). }
    iIntros "Hobj Hcounts". iSplitL "Hx"; first by iFrame. iSplitL "Hy"; first by iFrame.
    iExists roots. iFrame. by iApply ("Hclose" with "Hobj Hslot").
  Qed.
End Counts.
