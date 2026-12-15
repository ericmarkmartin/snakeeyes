From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Errors.
From SnakeEyes.CAPI Require Import Binary Errors.
From SnakeEyes.CPython Require Import TypeCode Subtype SubtypeFamilies GivenFields
  GivenDispatch GivenClass GivenLoop GivenTuple.

Section Matching.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable view : exception_view W O E.
  Variable env : given_symbols.
  Variable lib : group_symbols.
  Variable sub : subtype_symbols.

  Definition given_entries f : iProp Σ :=
    (fntbl_entry f (given_body env f) ∗ given_checks env ∗ group_entries env lib ∗
     subtype_helpers sub ∗ fntbl_entry (given_subtype env) (impl_PyType_IsSubtype (mro_fn sub)))%I.

  (* The lender chooses [available]. It need only include the target
     and its descendants in the target tuples, not every heap object. *)
  Definition class_targets (R : iProp Σ) (address : O -> loc) (available : O -> Prop) w cls : iProp Σ :=
    (□ ∀ target, ⌜available target⌝ -∗ ⌜class_valid view w target⌝ -∗
      header_bit R (address target) 26 false ∗ exception_class R (address target) ∗
      subtype_access (object_type_addr sub) (address cls) (address target)
        (subclass view w cls target) R)%I.

  Definition tuple_targets (R : iProp Σ) (address : O -> loc) (available : O -> Prop) w : iProp Σ :=
    (□ ∀ target children, ⌜available target⌝ -∗ ⌜group_items view w target = Some children⌝ -∗
      ⌜Forall available children⌝ ∗ header_bit R (address target) 26 true ∗
      group_size R (address target) (Z.of_nat (length children)) ∗
      child_cells address R (address target) 0 children)%I.

  Lemma read_match_children f R address available w p cls is_instance :
    given_entries f -∗ error_source R p (address cls) is_instance -∗
    exception_class R (address cls) -∗ class_targets R address available w cls -∗
    tuple_targets R address available w -∗ match_children view address w cls R f p available.
  Proof.
    iIntros "(#Hfn & #Hchecks & #Htuple & #Hhelpers & #Hsub)
      #Hsource #Hclass #Hclasses #Hgroups".
    iLöb as "IH". iIntros "!>" (target classes Havail Htargets).
    destruct Htargets as [target Hvalid|target children groups Hitems Htargets].
    - iDestruct ("Hclasses" $! target with "[] []") as "(#Hbit & #Htarget & #Haccess)"; try done.
      iPoseProof (read_subtype_from_heap with "Hhelpers Hsub Haccess") as "#Hread".
      rewrite /accepts /= orb_false_r.
      by iApply (read_given_one with "Hfn Hchecks Hsource Hclass Hbit Htarget Hread").
    - iDestruct ("Hgroups" $! target children with "[] []")
        as "(%Hchildren & #Hbit & #Hsize & #Hcells)"; try done.
      iIntros "!>" (Φ) "HR HΦ".
      iPoseProof "Hsource" as "[#Hheader _]".
      iDestruct (header_bounds with "Hheader HR") as "#Hp".
      iApply (wp_given_enter with "Hfn Hchecks Hp Hbit HR").
      iNext. iIntros (frame Hlayout) "Hargs Hlocals HR".
      iPoseProof (child_reads view address w cls R f p available _ 0 _ _ Htargets Hchildren
        with "IH Hcells") as "#Hreads".
      iApply (wps_given_group _ _ _ _ _ _ _ _ Hlayout
        with "[] Hreads Hargs Hlocals HR [HΦ]").
      + rewrite (child_plan_length _ _ _ _ _ _ Htargets).
        by iApply (read_group_size with "Hchecks Htuple Hsize").
      + by rewrite (child_plan_accepts _ _ _ _ _ _ Htargets).
  Qed.

  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  (* The representation connects the two arguments to this world's
     addresses. All subsequent obligations are data or field loans,
     including the actual tuple cells and the subtype traversal data. *)
  Definition given_heap : iProp Σ :=
    (□ ∀ p q obj cls target classes w err, ⌜given_class view w obj cls⌝ -∗
      ⌜targets view w target classes⌝ -∗
      let R := (receiver p obj ∗ receiver q target ∗ runtime w err)%I in
      R -∗ R ∗ ∃ (address : O -> loc) (available : O -> Prop) is_instance,
        ⌜p = address obj /\ q = address target /\ available target⌝ ∗
        error_source R p (address cls) is_instance ∗ exception_class R (address cls) ∗
        class_targets R address available w cls ∗ tuple_targets R address available w)%I.

  Lemma wp_PyErr_GivenExceptionMatches f :
    given_entries f -∗ given_heap -∗ given_matches_spec runtime receiver view f.
  Proof.
    iIntros "#Hentries #Hheap !>" (p q obj cls target classes w err Hclass Htargets) "Hp Hq Hw".
    iDestruct ("Hheap" $! p q obj cls target classes w err with "[] [] [$Hp $Hq $Hw]")
      as "[HR Hviews]"; try done.
    iDestruct "Hviews" as (address available is_instance [_ [-> Havail]])
      "(#Hsource & #Hclass & #Hclasses & #Htuples)".
    iPoseProof (read_match_children with "Hentries Hsource Hclass Hclasses Htuples") as "#Hmatch".
    iPoseProof ("Hmatch" $! target classes with "[] []") as "#Hread"; try done.
    iApply ("Hread" with "HR"). iIntros (v Hv) "($ & $ & $)".
    iPureIntro. by destruct (accepts view w cls classes).
  Qed.
End Matching.
