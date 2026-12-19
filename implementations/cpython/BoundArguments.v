From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Calls Methods VectorArguments VectorCall.
From SnakeEyes.CAPI Require Import Reference PointerArray VectorArray VectorCount VectorCall.
From SnakeEyes.CPython Require Import PrependCopy PrependAllocate PrependApi BoundVectorLoan.

Local Open Scope Z_scope.

Section Packed.
  Context {W Key S E : Type} `{Countable Id, !refinedcG Σ}.
  Variable m : vector_model W Id Key S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> Id -> iProp Σ.
  Variable address : Id -> loc.

  Definition bc_refs xs :=
    ([∗ list] x ∈ xs, live_argument receiver (address x) (Some x))%I.

  (* Evidence required at the invocation world. The packed contract
     can mention the tuple's identity, whereas the vector callback only
     sees its members. An arbitrary tuple service need not factor this way. *)
  Definition bc_positional w f args xs :=
    ready m FunctionEntry w f None (VectorArgs xs []) ∧
    ∀ out after, call_function (methods m) f xs w out after ->
      invoke (calls m) VectorCall f (Some args) None w out after.

  (* Lend one receiver per occurrence. Reassemble the tuple loan in
     the new world, even if the result aliases a member or is pending. *)
  Definition bc_unpack a f args w :=
    (receiver a args -∗ runtime w None -∗ ∃ q xs,
      ⌜(q ≤ 1)%Qp ∧ bc_positional w f args xs⌝ ∗
      pp_tuple a q (address <$> xs) ∗ bc_refs xs ∗ runtime w None ∗
      (∀ after err, pp_tuple a q (address <$> xs) -∗ bc_refs xs -∗ runtime after err -∗
         receiver a args ∗ runtime after err))%I.

  Definition bc_vector_frame a q u := VectorFrame (pp_source a) u NULL_loc q None.

  Lemma bc_count a q xs :
    pp_tuple a q (address <$> xs) -∗ ⌜Z.of_nat (length xs) < offset_bit⌝.
  Proof.
    iIntros "Htuple". iDestruct (pp_tuple_fits with "Htuple") as %Hfit.
    rewrite length_fmap in Hfit. have [Hrange _] := pp_sum _ Hfit.
    iPureIntro. change (Z.of_nat (length xs) < 2^63 - 1) in Hrange.
    rewrite /offset_bit. lia.
  Qed.

  Lemma bc_arguments a q u xs :
    (q ≤ 1)%Qp -> Z.of_nat (length xs) < offset_bit ->
    val_to_Z u u64 = Some (Z.of_nat (length (address <$> xs))) ->
    arguments receiver address FunctionEntry (bc_vector_frame a q u) None (VectorArgs xs []) ⊣⊢
    bc_refs xs ∗ pointer_array (pp_source a) q (address <$> xs).
  Proof.
    intros Hq Hlen Hu. rewrite length_fmap in Hu.
    rewrite /arguments /vector_values /bc_vector_frame /= app_nil_r.
    iSplit.
    - iIntros "(_ & _ & $ & $)".
    - iIntros "[$ $]". iSplit; last done. by iPureIntro; repeat split.
  Qed.
End Packed.
