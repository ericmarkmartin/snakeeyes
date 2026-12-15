From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed.
From SnakeEyes.CAPI Require Import Unary Reference.
From SnakeEyes.CPython Require Import Fields SizeDispatch SequenceCheck Probe FeatureSizes
  Payload IndexedCode IndexFields.

Local Open Scope Z_scope.

Section Loans.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : array_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  (* Each read borrows exactly the representation returned by the
     operation. In particular a mutable list can retain a full size
     cell and a whole allocation ticket across this interface. *)
  Definition array_loans kind : iProp Σ :=
    (□ ∀ p o w items i, ⌜contents model kind w o = Some items⌝ -∗
      receiver p o -∗ runtime w None -∗
      let restore := (receiver p o ∗ runtime w None)%I in
      (∃ t flags, ⌜feature flags (1 ≪ index_bit kind) = true⌝ ∗
        object_type p t ∗ type_flags t flags ∗
        (object_type p t -∗ type_flags t flags -∗ restore)) ∧
      (∃ size : iProp Σ, size ∗
        (∀ get, fntbl_entry get impl_Py_SIZE -∗
          reads_size size (call_ptr get p) (Z.of_nat (length items))) ∗
        (size -∗ restore)) ∧
      (∀ x, ⌜at_index items i = Some x⌝ -∗
        ⌜live w x ∧ (address w x).2 ≠ 0⌝ ∗ loc_in_bounds (address w x) 0 ∗
        ∃ cell : iProp Σ, cell ∗
          (∀ a b iv, ⌜has_layout_loc a void*⌝ -∗ ⌜has_layout_loc b (it_layout ssize_t)⌝ -∗
            ⌜val_to_Z iv ssize_t = Some i⌝ -∗
            reads_ptr (a ↦ val_of_loc p ∗ b ↦ iv ∗ cell) (item_expr kind a b) (address w x)) ∗
          (cell -∗ restore)))%I.

  (* Read-only array projections remain sufficient. *)
  Lemma array_heap_loans kind :
    array_heap model runtime receiver live address kind -∗ array_loans kind.
  Proof.
    iIntros "#Hheap !>" (p o w items i Hitems) "Hp Hw".
    iDestruct ("Hheap" $! p o w items i with "[] Hp Hw") as
      "[(Hfamily & Hlen & Hcell) Hclose]"; first done.
    iSplit.
    - iDestruct "Hfamily" as (t flags Hflags) "[Htype Hflags]".
      iExists t, flags. iFrame "Htype Hflags". iSplit; first done.
      iIntros "Htype Hflags". iApply ("Hclose" with "[$Hlen $Hcell Htype Hflags]").
      iExists t, flags. by iFrame.
    - iSplit.
      + iExists (var_size p (Z.of_nat (length items))). iFrame "Hlen". iSplitR.
        { iIntros (get) "Hget". by iApply (read_Py_SIZE with "Hget"). }
        iIntros "Hlen". by iApply ("Hclose" with "[$Hfamily $Hlen $Hcell]").
      + iIntros (x Hx). rewrite /array_fields Hx.
        iDestruct "Hcell" as "(%Hlive & #Hbounds & Hentry)".
        iSplit; first done. iFrame "Hbounds".
        iExists (item_entry kind p i (address w x)). iFrame "Hentry". iSplitR.
        { iIntros (a b iv Ha Hb Hi). by iApply read_item_expr. }
        iIntros "Hentry". by iApply ("Hclose" with "[$Hfamily $Hlen $Hbounds $Hentry]").
  Qed.
End Loans.
