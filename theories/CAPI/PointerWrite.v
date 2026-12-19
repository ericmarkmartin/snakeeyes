From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Forward Parameters PointerArray.

(* A delayed store consumes exclusive access, then hands the updated
   word to the next step. The old word need not be read. *)
Section Store.
  Context `{!refinedcG Σ}.

  Definition writes (p : loc) (v : val) (next : iProp Σ) :=
    (⌜has_layout_val v void*⌝ ∗ p ↦|void*| ∗
      (⌜has_layout_loc p void*⌝ -∗ p ↦ v -∗ next))%I.

  Lemma write_array p xs (i : nat) old (new : loc) next :
    xs !! i = Some old -> pointer_array p 1 xs -∗
    (pointer_array p 1 (<[i:=new]> xs) -∗ next) -∗
    writes (p offset{void*}ₗ i) (val_of_loc new) next.
  Proof.
    iIntros (Hindex) "Harray Hk".
    iDestruct (pointer_array_cell _ _ _ _ _ Hindex with "Harray") as "(%Ha & Hx & Hback)".
    iSplit; first by iPureIntro; apply val_of_loc_n_length.
    iSplitL "Hx".
    - iExists (val_of_loc old). iFrame. eauto using val_of_loc_n_length.
    - iIntros "_ Hnew". by iApply "Hk"; iApply "Hback".
  Qed.

  Lemma wps_write p v next s Q Φ :
    writes p v next -∗ (next -∗ WPs s {{ Q, Φ }}) -∗
    WPs (Val p <-{PtrOp} Val v; s) {{ Q, Φ }}.
  Proof.
    iIntros "(%Hwidth & Hp & Hput) Hk".
    iApply (wps_store _ _ _ PtrOp _ _ Hwidth with "Hp").
    iIntros (Hp) "Hp". iApply "Hk". by iApply ("Hput" with "[] Hp").
  Qed.

  Variable params : list parameter.
  Variable ls : list loc.
  Variable vs : list val.
  Hypothesis layout : Forall2 has_layout_loc ls (stack_arg <$> params).*2.
  Local Notation frame := ([∗ list] l;v ∈ ls;vs,l ↦ v)%I.

  Lemma wps_through (i : nat) name p v next s Q Φ :
    params !! i = Some (name,PtrOp) -> vs !! i = Some (val_of_loc p) ->
    frame -∗ writes p v next -∗ (frame -∗ next -∗ WPs s {{ Q, Φ }}) -∗
    WPs (!{PtrOp} (Val (default NULL_loc (ls !! i))) <-{PtrOp} Val v; s) {{ Q, Φ }}.
  Proof.
    iIntros (Hi Hp) "Hargs Hput Hk". wps_bind.
    iApply (wp_pointer_parameter _ _ _ _ _ _ _ layout Hi Hp with "Hargs").
    iIntros "Hargs". iApply (wps_write with "Hput"). by iApply "Hk".
  Qed.

  Lemma wps_indexed (i j : nat) dest src p y it offset k next s Q Φ :
    params !! i = Some (dest,PtrOp) -> vs !! i = Some (val_of_loc p) ->
    params !! j = Some (src,PtrOp) -> vs !! j = Some (val_of_loc y) ->
    val_to_Z offset it = Some k ->
    frame -∗ writes (p offset{void*}ₗ k) (val_of_loc y) next -∗
    (frame -∗ next -∗ WPs s {{ Q, Φ }}) -∗
    WPs ((!{PtrOp} (Val (default NULL_loc (ls !! i)))) at_offset{void*, PtrOp, IntOp it}
      (Val offset) <-{PtrOp} use{PtrOp} (Val (default NULL_loc (ls !! j))); s) {{ Q, Φ }}.
  Proof.
    iIntros (Hi Hp Hj Hy Hk) "Hargs Hput Hnext".
    iAssert (loc_in_bounds (p offset{void*}ₗ k) 0) as "#Hbounds".
    { iDestruct "Hput" as "(_ & Hslot & _)". iDestruct "Hslot" as (v _ _) "Hv".
      by iApply (heap_mapsto_loc_in_bounds_0 with "Hv"). }
    wps_bind. iApply (wp_pointer_parameter _ _ _ _ _ _ _ layout Hj Hy with "Hargs").
    iIntros "Hargs". set value := val_of_loc y. wps_bind. wp_bind.
    iApply (wp_pointer_parameter _ _ _ _ _ _ _ layout Hi Hp with "Hargs").
    iIntros "Hargs".
    iApply (wp_ptr_offset with "Hbounds"); [apply val_to_of_loc|done|]. iNext.
    iApply (wps_write with "Hput"). by iApply "Hnext".
  Qed.
End Store.
