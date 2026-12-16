From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Indexed PointerArray.
From SnakeEyes.CPython Require Import Fields SizeDispatch Probe SequenceCheck Payload TypeOps ReferenceCounts
  ReservePool IndexLoans ListRuntime ListSetWrite TupleCollectCode TupleArrayFrame TupleCommit.

Local Open Scope Z_scope.

Section Inline.
  Context `{!refinedcG Σ}.

  (* Preserve the exact array fraction. In particular, reading an element
     of a newly published tuple returns all of its original storage. *)
  Lemma read_inline_item a b p iv i q xs y :
    has_layout_loc a void* -> has_layout_loc b (it_layout ssize_t) ->
    val_to_Z iv ssize_t = Some i -> 0 ≤ i -> xs !! (Z.to_nat i) = Some y ->
    loc_in_bounds p (ly_size struct_tupleobject) -∗
    reads_ptr (a ↦ val_of_loc p ∗ b ↦ iv ∗ pointer_array (tuple_start p) q xs)
      (tuple_item_expr a b) y.
  Proof.
    iIntros (Ha Hb Hi Hpos Hy) "#Hp !>". iIntros (Φ) "(Ha & Hb & Hxs) HΦ".
    iDestruct (pointer_array_cell _ _ _ _ _ Hy with "Hxs") as "(%Hcell & Hslot & Hclose)".
    iPoseProof (heap_mapsto_loc_in_bounds_0 with "Hslot") as "#Hitem".
    iPoseProof (read_local a p Ha) as "#Hlocal".
    iPoseProof (read_cast with "Hlocal") as "#Hcast".
    rewrite /tuple_item_expr. wp_bind.
    iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
    set arg := UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val a))%E. wp_bind. subst arg.
    iApply ("Hcast" with "Ha"). iIntros "Ha". wp_bind.
    iApply (wp_get_member with "Hp"); [apply val_to_of_loc|by eexists|]. iNext.
    wp_bind. iApply (wp_ptr_offset with "Hitem"); [apply val_to_of_loc|by rewrite Z2Nat.id|]. iNext.
    iApply (wp_deref with "Hslot"); [by right|apply val_to_of_loc|done|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Hslot". rewrite mem_cast_id_loc.
    iPoseProof ("Hclose" with "Hslot") as "Hxs". rewrite (list_insert_id _ _ _ Hy).
    by iApply ("HΦ" with "[$Ha $Hb $Hxs]").
  Qed.
End Inline.

Section Loans.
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
  Local Notation receiver := (list_handle γ ptr resident).
  Local Notation arrays := (storage_arrays effects).
  Local Notation alive := (λ w, live (sequence_heap w)).
  Local Notation address := (λ (_ : sequence_world Id) x, ptr x).
  Local Notation cls := (family_class effects TuplePayload).
  Implicit Types (ys : list Id) (h : sequence_header Id).

  Definition tuple_fields q h ys flags p : iProp Σ :=
    (⌜feature flags (1 ≪ 26) = true⌝ ∗ loc_in_bounds p (ly_size struct_tupleobject) ∗
      object_type p (ptr (sequence_class h)) ∗ type_flags (ptr (sequence_class h)) flags ∗
      var_size p (length ys) ∗ pointer_array (tuple_start p) q (ptr <$> ys))%I.

  (* The header can also describe a tuple subclass. The C accessors
     check a feature bit and read the inline payload without dispatch. *)
  Definition tuple_reader q h ys flags p x :=
    (receiver p x ∗ published γ η x q h TuplePayload ys ∗ tuple_fields q h ys flags p)%I.

  Lemma fresh_tuple_reader ys flags p x :
    feature flags (1 ≪ 26) = true ->
    receiver p x ∗ tuple_row γ η ptr effects x ys ∗ type_flags (ptr cls) flags ⊣⊢
    tuple_reader 1 (fresh_header effects TuplePayload) ys flags p x.
  Proof.
    intros Hflag. iSplit.
    - iIntros "([-> Hx] & (Hpub & Hb & Htype & Hsize & Harray) & Hflags)".
      rewrite /tuple_reader /tuple_fields /fresh_header /=. iFrame. done.
    - iIntros "([-> Hx] & Hpub & _ & Hb & Htype & Hflags & Hsize & Harray)".
      rewrite /tuple_row /stored_tuple /fresh_header /=. iFrame. done.
  Qed.

  Lemma tuple_reader_contents q h ys flags p x w err :
    tuple_reader q h ys flags p x -∗ runtime w err -∗
    ⌜contents arrays TuplePayload w x = Some ys⌝.
  Proof.
    iIntros "(_ & Hpub & _) (%roots & %pool & _ & Hseq & _)".
    iDestruct (payload_lookup with "Hseq Hpub") as %Hrow.
    iPureIntro. by apply (public_contents effects _ _ _ _ _ Hrow).
  Qed.

  (* The same field loans also support a fully initialized private
     tuple during a displaced item's deallocation. Its runtime has
     already separated the dying object's count from all other counts. *)
  Lemma tuple_fields_loans q h ys flags
      (state : sequence_world Id -> option loc -> iProp Σ)
      (arg : loc -> Id -> iProp Σ) :
    (□ ∀ p x w, arg p x -∗ state w None -∗
       ⌜contents arrays TuplePayload w x = Some ys⌝ ∗ ⌜items_live w ys⌝ ∗
       (∀ y, ⌜y ∈ ys⌝ -∗ loc_in_bounds (ptr y) 0) ∗
       tuple_fields q h ys flags p ∗
       (tuple_fields q h ys flags p -∗ arg p x ∗ state w None)) -∗
    array_loans arrays state arg alive address TuplePayload.
  Proof.
    iIntros "#Hopen !>" (p x w items i Hitems) "Hreader Hw".
    iDestruct ("Hopen" with "Hreader Hw") as "(%Hstored & %Hlive & Hbounds & Hfields & Hclose)".
    rewrite Hstored in Hitems. injection Hitems as <-.
    iDestruct "Hfields" as "(%Hflag & #Hb & Htype & Hflags & Hn & Harray)".
    iSplit.
    - iExists (ptr (sequence_class h)), flags. iFrame "Htype Hflags". iSplit; first done.
      iIntros "Htype Hflags". iApply "Hclose". by iFrame "Hb ∗".
    - iSplit.
      + iExists (var_size p (length ys)). iFrame "Hn". iSplitR.
        { iIntros (get) "Hget". by iApply (read_Py_SIZE with "Hget"). }
        iIntros "Hn". iApply "Hclose". by iFrame "Hb ∗".
      + iIntros (y Hhit).
        have Hy := index_member _ _ _ Hhit.
        iPoseProof ("Hbounds" $! y with "[]") as "#Hy"; first done.
        iSplit.
        { iDestruct (loc_in_bounds_ptr_in_range with "Hy") as %[Hlo _].
          iPureIntro. split; first by apply Hlive. change (1 ≤ (ptr y).2) in Hlo. lia. }
        iFrame "Hy". iExists (pointer_array (tuple_start p) q (ptr <$> ys)).
        iFrame "Harray". iSplitR.
        { iIntros (a b iv Ha Hb' Hiv).
          have Hi0 : 0 ≤ i by rewrite /at_index in Hhit;
            destruct (i <? 0) eqn:Hi; [discriminate|by apply Z.ltb_ge].
          have Hlookup := at_index_lookup _ _ _ Hhit.
          iApply (read_inline_item _ _ _ _ _ _ _ _ Ha Hb' Hiv Hi0 with "Hb").
          by rewrite list_lookup_fmap Hlookup. }
        iIntros "Harray". iApply "Hclose". by iFrame "Hb ∗".
  Qed.

  Lemma tuple_read_loans q h ys flags :
    ⊢ array_loans arrays runtime (tuple_reader q h ys flags) alive address TuplePayload.
  Proof.
    iApply tuple_fields_loans. iIntros "!>" (p x w) "Hreader Hw".
    iDestruct (tuple_reader_contents with "Hreader Hw") as %Hstored.
    iDestruct "Hreader" as "(Hp & Hpub & Hfields)".
    iDestruct "Hw" as (roots pool Hr) "(Hseq & Hcounts & Hupper & Hrows & Hreserve)".
    iDestruct (published_live with "Hseq Hpub") as %Hlive.
    iAssert (∀ y, ⌜y ∈ ys⌝ -∗ loc_in_bounds (ptr y) 0)%I as "#Hbounds".
    { iIntros (y Hy).
      iDestruct (expose_count _ _ _ _ _ (Hlive y Hy) with "Hcounts") as (k _) "[[Hb _] _]".
      iApply (loc_in_bounds_shorten with "Hb"). lia. }
    iFrame "Hbounds Hfields". iSplit; first done. iSplit; first done.
    iIntros "Hfields". iFrame "Hp Hpub Hfields". iExists roots, pool. by iFrame.
  Qed.
End Loans.
