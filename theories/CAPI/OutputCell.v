From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract OutputCell.
From SnakeEyes.CAPI Require Import Binding Scalar.

Section Output.
  Context `{!refinedcG Σ}.
  Variable value_type flag_type : int_type.

  Definition writable_int slot := (slot ↦|it_layout flag_type|)%I.
  Definition stored_int slot (n : Z) :=
    (∃ flag, ⌜val_to_Z flag flag_type = Some n⌝ ∗ slot ↦ flag)%I.

  Context {A R : Type}.
  Variable results : R -> Z * Z.
  Variable call : A -> loc -> expr.

  (* Leave the output cell to the contract. Only the first component
     of the encoding is constrained by the C return value. *)
  Definition separate_scalar : binding Σ (A * loc) R :=
    caesium_binding (λ args, call args.1 args.2)
      (λ v out, val_to_Z v value_type = Some (results out).1).

  Lemma hide_scalar p Φ :
    run (hide_cell writable_int stored_int (λ out, (results out).2) separate_scalar) p Φ ⊣⊢
    run (scalar_output value_type flag_type results call) p Φ.
  Proof.
    iSplit; iIntros "H"; iIntros (slot) "Hs";
      iApply (wp_wand with "(H Hs)"); iIntros (v) "H".
    - iDestruct "H" as (out Hv) "[Hs H]". iDestruct "Hs" as (flag Hflag) "Hs".
      iExists out, flag. by iFrame.
    - iDestruct "H" as (out flag [Hv Hflag]) "[Hs H]".
      iExists out. iFrame "H". iSplit; first done. iExists flag. by iFrame.
  Qed.
End Output.

Section ScalarContract.
  Context `{!refinedcG Σ} {W O E H R : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable value_type flag_type : int_type.
  Variable results : api_result R E -> Z * Z.
  Variable call : H -> loc -> expr.
  Variable action : O -> W -> api_result R E -> Z -> W -> Prop.
  Variable original : O -> effect W R E.
  Local Notation separate := (separate_scalar value_type results call).
  Local Notation hidden := (scalar_output value_type flag_type results call).

  Lemma run_scalar_projection p x w :
    (forall out flag after, action x w out flag after ->
      original x w out after /\ flag = (results out).2) ->
    cell_spec runtime receiver (writable_int flag_type) (stored_int flag_type)
      action separate -∗ receiver p x -∗ runtime w None -∗
    run hidden p (unary_post runtime receiver original p x w).
  Proof. intros Hproject. rewrite -(hide_scalar value_type flag_type results call p). by apply run_projection. Qed.

  Theorem scalar_cell_equiv :
    (forall x w out flag after, action x w out flag after <->
      original x w out after /\ flag = (results out).2) ->
    cell_spec runtime receiver (writable_int flag_type) (stored_int flag_type)
      action separate ⊣⊢ unary_spec runtime receiver original hidden.
  Proof.
    intros Hproject. rewrite (cell_projection runtime receiver _ _ action separate original
      (λ out, (results out).2) Hproject).
    iSplit; iIntros "#H !>" (p x w) "Hp Hw"; iPoseProof ("H" with "Hp Hw") as "Hrun".
    - by iEval (rewrite (hide_scalar value_type flag_type results call p)) in "Hrun".
    - by rewrite (hide_scalar value_type flag_type results call p).
  Qed.
End ScalarContract.
