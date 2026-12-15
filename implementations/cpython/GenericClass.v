From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects ObjectInit.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CPython Require Import ReferenceCounts GCType GenericNew GenericSize GenericWorker.

Section Graph.
  Context `{!refinedcG Σ, !objectsG Σ loc}.
  Variable γ : object_names.
  Variable profile : loc -> option instance_layout.
  Variable slot : loc.
  Variable layout_ok : instance_layout -> Prop.
  Variable flags_ok : Z -> Prop.

  (* The caller supplies the class fact, measured sizes and flags
     together with the stock allocator slot. They survive the call. *)
  Definition allocation_class h cls : iProp Σ :=
    (⌜h = cls⌝ ∗ ∃ q row bases l flags,
       ⌜kind row = ClassBases bases ∧ profile cls = Some l ∧ layout_ok l ∧ flags_ok flags⌝ ∗
       object_fact γ cls q row ∗ alloc_field h slot ∗ instance_extent h l ∗ collector_flags h flags)%I.

  Local Notation borrow := (counted_receiver γ (λ p : loc, p)).

  Lemma open_allocation_class h cls l :
    profile cls = Some l ->
    allocation_class h cls -∗
    ∃ q row bases flags,
      ⌜kind row = ClassBases bases ∧ layout_ok l ∧ flags_ok flags⌝ ∗
      object_fact γ cls q row ∗ borrow h cls ∗
      alloc_field h slot ∗ instance_extent h l ∗ collector_flags h flags.
  Proof.
    iIntros (Hl) "[%Heq H]".
    iDestruct "H" as (q row bases l' flags (Hkind & Hl' & Hplain & Hflags))
      "([Hsave Hpass] & Hslot & Hext & Hflags)".
    have Heql : l' = l by congruence. subst l'.
    iExists (q/2)%Qp, row, bases, flags. iSplit; first done.
    iFrame "Hsave Hslot Hext Hflags". iSplit; first done. by iExists (q/2)%Qp, row; iFrame.
  Qed.

  Lemma close_allocation_class h cls q row bases l flags :
    kind row = ClassBases bases -> profile cls = Some l -> layout_ok l -> flags_ok flags ->
    object_fact γ cls q row -∗ borrow h cls -∗ alloc_field h slot -∗
    instance_extent h l -∗ collector_flags h flags -∗ allocation_class h cls.
  Proof.
    iIntros (Hkind Hl Hplain Hflags) "Hsaved [%Heq Hborrow] Hslot Hextent Hflags".
    iDestruct "Hborrow" as (q' row') "Hborrow".
    iDestruct (object_agree with "Hsaved Hborrow") as %<-.
    iCombine "Hsaved Hborrow" as "Hfact".
    iSplit; first done. iExists (q + q')%Qp, row, bases, l, flags. by iFrame.
  Qed.
End Graph.

Section Plain.
  Context `{!refinedcG Σ, !objectsG Σ loc}.
  Variable γ : object_names.
  Variable profile : loc -> option instance_layout.
  Variable slot : loc.

  Definition ordinary_class := allocation_class γ profile slot unprefixed plain_flags.
  Definition open_ordinary_class := open_allocation_class γ profile slot unprefixed plain_flags.
  Definition close_ordinary_class := close_allocation_class γ profile slot unprefixed plain_flags.
End Plain.
