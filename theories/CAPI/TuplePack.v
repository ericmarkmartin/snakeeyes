From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result TuplePack.
From SnakeEyes.Iris Require Import Contract ArgumentList TuplePack.
From SnakeEyes.CAPI Require Import Binding ObjectCall Reference Ssize.

Definition pack_call (api : loc) (arg : val * list loc) : expr :=
  Call (Val api) (Val arg.1 :: ((λ p : loc, Val p) <$> arg.2)).

Section Packing.
  Context `{!refinedcG Σ} {W Id E : Type}.
  Variable m : tuple_model W Id E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.

  Definition argument h x := live_argument receiver h (Some x).
  Definition pack_api arity api :=
    pack_spec m runtime argument index_value arity (object_binding owned (pack_call api)).

  Lemma wp_pack arity api v (args loans : list (loc * Id)) w :
    length args = arity -> index_value v (Z.of_nat arity) -> covers loans args ->
    pack_api arity api -∗ borrowed_list argument loans -∗ runtime w None -∗
    WP pack_call api (v,args.*1) {{ r,
      borrowed_list argument loans ∗ object_post runtime owned (pack m args.*2 w) r }}.
  Proof.
    iIntros (Hlen Hv Hcover) "#Hapi Hargs Hw".
    iPoseProof ("Hapi" $! v args loans w with "[] Hargs Hw") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (v') "H".
    iDestruct "H" as (out) "[Href H]". iDestruct "H" as (after Hstep) "[$ Hw]".
    iExists out,after. iSplit; first done. destruct out; by iFrame.
  Qed.
End Packing.
