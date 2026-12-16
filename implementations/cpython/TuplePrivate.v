From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed Construction SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import PointerArray.
From SnakeEyes.CPython Require Import SizeDispatch Payload Increment CountWord ListSetWrite
  TupleArrayFrame TupleNewFrame TupleNewCode.

Local Open Scope Z_scope.

Section Private.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable effects : sequence_effects Id loc.
  Local Notation cls := (family_class effects TuplePayload).
  Implicit Types (slots : list (option Id)) (ys : list Id) (x y : Id).

  Definition tuple_slot (s : option Id) := default NULL_loc (ptr <$> s).

  (* While the object is private, its count belongs to the builder.
     Each filled slot accounts for a root in the public runtime. The
     final publication transfers precisely these roots into graph edges. *)
  Definition private_tuple x slots :=
    (⌜outside x = 0%nat⌝ ∗ loc_in_bounds (ptr x) (ly_size struct_tupleobject) ∗
      low_count (ptr x) 1 ∗ upper_half (ptr x) ∗ object_type (ptr x) (ptr cls) ∗
      var_size (ptr x) (length slots) ∗ low_count (ptr cls) (max_int u32) ∗
      pointer_array (tuple_start (ptr x)) 1 (tuple_slot <$> slots) ∗
      [∗ list] s ∈ slots, previous_root γ s)%I.

  Lemma tuple_slots_full ys : tuple_slot <$> (Some <$> ys) = ptr <$> ys.
  Proof. by rewrite -list_fmap_compose. Qed.

  Lemma tuple_slots_vacant n :
    tuple_slot <$> vacant n = repeat NULL_loc (Z.to_nat n).
  Proof. rewrite /vacant. induction (Z.to_nat n) as [|m IH]; first done. by rewrite fmap_cons IH. Qed.

  Lemma tuple_vacant_roots n :
    ⊢ [∗ list] s ∈ vacant n, previous_root γ s.
  Proof. rewrite /vacant. induction (Z.to_nat n); first done. by rewrite big_sepL_cons /= left_id. Qed.

  Lemma transfer_slot_root slots i old y :
    at_index slots i = Some old ->
    root γ y -∗ ([∗ list] s ∈ slots, previous_root γ s) -∗
    previous_root γ old ∗ ([∗ list] s ∈ replace_at slots i (Some y), previous_root γ s).
  Proof.
    intros Hi. have Hlookup := at_index_lookup _ _ _ Hi.
    rewrite /replace_at -{1}(take_drop_middle _ _ _ Hlookup) !big_sepL_app !big_sepL_cons.
    iIntros "Hy [Hpre [Hold Hrest]]". by iFrame.
  Qed.

  Lemma tuple_vacant x n :
    0 < n -> outside x = 0%nat ->
    loc_in_bounds (ptr x) (ly_size struct_tupleobject) -∗
    low_count (ptr x) 1 -∗ upper_half (ptr x) -∗
    object_type (ptr x) (ptr cls) -∗ var_size (ptr x) n -∗
    low_count (ptr cls) (max_int u32) -∗ tuple_cleared (ptr x) n -∗
    private_tuple x (vacant n).
  Proof.
    iIntros (Hn Houtside) "Hb Hlo Hhi Htype Hn Hsat Harray".
    rewrite /private_tuple tuple_slots_vacant (@vacant_length Id n ltac:(lia)).
    iFrame. iSplit; first done. by iApply tuple_vacant_roots.
  Qed.
End Private.
