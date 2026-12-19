From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory DictWalk VectorArguments.
From SnakeEyes.CAPI Require Import Ssize PointerArray DictWalk.
From SnakeEyes.CPython Require Import IndexStrong BoundArguments StackUnpackFrame
  StackUnpackScan StackUnpackFill StackUnpack StackUnpackItems StackUnpackCursor.

Local Open Scope Z_scope.

Section Sources.
  Context {W Id E : Type} `{!refinedcG Σ}.
  Variable model : walk_model W Id E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable live : W -> Id -> Prop.
  Variable address : Id -> loc.
  Local Notation at_w := (λ _ : W, address).

  (* The source snapshot is needed only while copying. Storage for any
     duplicated value in the result requires a distinct temporary owner. *)
  Theorem su_sources token dict e t src k slot names q xs kws w obj sparse Φ :
    positions model w obj = Some sparse -> live_entries sparse = kws ->
    Z.of_nat (length sparse) ≤ max_int ssize_t ->
    Forall (λ x, live w x ∧ (address x).2 ≠ 0) xs ->
    dict_next_spec model runtime receiver live at_w (su_next e) -∗
    retain_item runtime owned live at_w (su_retain e) -∗
    su_key_loans model runtime address w kws -∗
    pointer_array src q (address <$> xs) -∗ receiver k obj -∗ runtime w None -∗
    (pointer_array src q (address <$> xs) -∗ receiver k obj -∗
      bc_refs owned address (vector_keys (VectorArgs xs kws)) -∗
      bc_refs owned address (vector_values (VectorArgs xs kws)) -∗ runtime w None ==∗
      su_filled token dict e t slot names (address <$> xs) (su_rows model address w kws) Φ) -∗
    su_inputs token dict e t src k slot names (address <$> xs) (su_rows model address w kws) Φ.
  Proof.
    iIntros (Hs Hkws Hsize Hxs) "#Hnext #Hretain Hloans Hsrc Hk Hw Hdone".
    iExists q. iFrame "Hsrc".
    iApply (su_copy_items runtime owned live address e w xs _ Hxs with "Hretain Hw").
    iIntros "Hxs Hw Hsrc".
    iApply (su_cursor model runtime receiver owned live address e k obj w sparse 0 kws _
      Hs Hsize ltac:(lia) Hkws with "Hnext Hretain Hloans Hk Hw").
    iIntros "Hkeys Hvalues Hk Hw".
    iApply ("Hdone" with "Hsrc Hk Hkeys [Hxs Hvalues] Hw").
    by rewrite /bc_refs /vector_values /= big_sepL_app; iFrame.
  Qed.

  (* Flattening is by occurrence, independently for the names tuple
     and the value array. The names never enter the array itself. *)
  Lemma su_flatten w xs kws :
    let rows := su_rows model address w kws in
    let args := VectorArgs xs kws in
    sr_key <$> rows = address <$> vector_keys args ∧
    (address <$> xs) ++ (sr_value <$> rows) = address <$> vector_values args.
  Proof.
    rewrite /su_rows /vector_keys /vector_values /= fmap_app -!list_fmap_compose. done.
  Qed.
End Sources.
