From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects DictWalk Memory
  VectorArguments VectorCall PackedArguments.
From SnakeEyes.CAPI Require Import DictWalk Unary.
From SnakeEyes.CPython Require Import IndexStrong TupleSlots TupleArrayFrame
  TupleNewCode TupleNewFrame TupleNew VectorDictFrame StackUnpackFrame
  StackUnpackSize StackUnpack StackUnpackResult StackUnpackLoans.

Local Open Scope Z_scope.

Section Factory.
  Context {W Key S E : Type} `{Countable Id, !refinedcG Σ}.
  Variable m : vector_model W Id Key S E.
  Variable walk : walk_model W Id E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable source receiver : loc -> Id -> iProp Σ.
  Variable live : W -> Id -> Prop.
  Variable address : Id -> loc.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable release : Id -> option E -> W -> W -> Prop.
  Variable dict : dict_symbols.
  Variable prepare : effect W (expanded_args Id) E.
  Local Notation at_w := (λ _ : W, address).

  (* The packed dispatcher requests expansion only for a nonempty
     dictionary. The allocation service supplies writable storage and
     the tracker's metadata. The generated PyTuple_New zeroes the slots. *)
  Definition su_factory a e t src k xs kws w (R : iProp Σ) :=
    (∀ iv, ⌜val_to_Z iv i64 = Some (Z.of_nat (length kws))⌝ -∗
      WP Call (Val (ta_alloc a)) [Val iv] {{ r,
        (⌜r = val_of_loc NULL_loc⌝ ∗ R ∗ su_fail runtime prepare w) ∨
        (∃ p, ⌜r = val_of_loc p⌝ ∗ loc_in_bounds p (ly_size struct_tupleobject) ∗
          inline_space (tuple_start p) (length kws) ∗
          WP call_ptr (ta_track a) p {{ _,
            su_readable m walk runtime source receiver live address token release dict prepare
              e t src k p xs kws w R }}) }})%I.

  Lemma su_allocate_from_tuple a e t src k slot v xs kws w R :
    kws ≠ [] -> val_to_Z v i64 = Some (Z.of_nat (length xs)) ->
    su_over (length xs) (length kws) = false ->
    fntbl_entry (su_tuple e) (tuple_new_body a) -∗
    dict_next_spec walk runtime source live at_w (su_next e) -∗
    retain_item runtime receiver live at_w (su_retain e) -∗
    slot ↦|void*| -∗ su_factory a e t src k xs kws w R -∗
    su_allocate token dict e t src k slot (length xs) (length kws)
      (su_result m runtime receiver address release dict prepare slot v xs kws w R).
  Proof.
    iIntros (Hkws Hv Hfit) "Htuple #Hnext #Hretain Hslot Hfactory". iIntros (iv Hiv).
    iApply (wp_PyTuple_New _ _ _ _ _ Hiv with "Htuple").
    have Hpos : 0 < Z.of_nat (length kws) by destruct kws; simpl; [done|lia].
    rewrite decide_False; last lia.
    iApply (wp_wand with "(Hfactory [])"); first done.
    iIntros (r) "[Herror|Hsuccess]".
    - iDestruct "Herror" as "(-> & HR & Hfail)".
      iLeft. iSplit; first done. iLeft. iSplit; first done.
      by iApply (su_null with "Hslot HR Hfail").
    - iDestruct "Hsuccess" as (p ->) "(#Hb & Hspace & Htrack)".
      iRight. iExists p. iSplit; first done.
      rewrite Nat2Z.id. iFrame "Hb Hspace". iIntros "Hcleared".
      iApply (wp_wand with "Htrack"). iIntros (u) "Hread".
      by iApply (su_snapshot_from_loans m walk runtime source receiver live address
        token release dict prepare e t src k slot p v xs kws w R Hv Hfit
        with "Hnext Hretain Hslot Hb Hcleared Hread").
  Qed.
End Factory.
