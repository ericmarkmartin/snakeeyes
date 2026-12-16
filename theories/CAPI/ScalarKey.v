From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Effects Keyed KeyedRefinement.
From SnakeEyes.CAPI Require Import Binary Keyed Scalar.

Section ScalarKey.
  Context `{!refinedcG Σ} {W O E K R : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable key : loc -> K -> iProp Σ.
  Variable valid : W -> O -> K -> Prop.
  Variable ty : int_type.
  Variable encode : R -> Z.
  Variable sentinel : Z.
  Local Notation entry api := (scalar_binding ty encode sentinel (key_expr api)).
  Implicit Types (source target : O -> K -> effect W R E).

  Definition scalar_key_post source p q x k w v : iProp Σ :=
    (receiver p x ∗ key q k ∗ scalar_post runtime ty encode sentinel (source x k w) v)%I.

  Lemma scalar_keyed_equiv source api :
    (□ ∀ p q x k w, ⌜valid w x k⌝ -∗ receiver p x -∗ key q k -∗ runtime w None -∗
      WP call_pair api p q {{ scalar_key_post source p q x k w }})%I ⊣⊢
    keyed_spec runtime receiver key valid source (entry api).
  Proof.
    iSplit; iIntros "#Hapi !>" (p q x k w Hvalid) "Hp Hq Hw";
      iPoseProof ("Hapi" with "[//] Hp Hq Hw") as "H".
    - rewrite -scalar_resources_equiv.
      iApply (wp_wand with "H"). iIntros (v) "($ & $ & $)".
    - iEval (rewrite -scalar_resources_equiv) in "H".
      iApply (wp_wand with "H"). iIntros (v) "[[$ $] $]".
  Qed.

  Lemma wp_scalar_key_as source target api p q x k w :
    valid w x k ->
    (forall out after, source x k w out after -> target x k w out after) ->
    keyed_spec runtime receiver key valid source (entry api) -∗
    receiver p x -∗ key q k -∗ runtime w None -∗
    WP call_pair api p q {{ scalar_key_post target p q x k w }}.
  Proof.
    iIntros (Hvalid Hstep) "Hapi Hp Hq Hw".
    iPoseProof (run_keyed_as runtime receiver key valid source target (entry api)
      p q x k w Hvalid Hstep with "Hapi Hp Hq Hw") as "H".
    iEval (rewrite -scalar_resources_equiv) in "H".
    iApply (wp_wand with "H"). iIntros (v) "[[$ $] $]".
  Qed.

  Lemma wp_scalar_key_known source api p q x k w out after :
    valid w x k ->
    (forall r last, source x k w r last -> r = out /\ last = after) ->
    keyed_spec runtime receiver key valid source (entry api) -∗
    receiver p x -∗ key q k -∗ runtime w None -∗
    WP call_pair api p q {{ v, ⌜val_to_Z v ty = Some (encode_result encode sentinel out).1⌝ ∗
      receiver p x ∗ key q k ∗ runtime after (pending out) }}.
  Proof.
    iIntros (Hvalid Hknown) "Hapi Hp Hq Hw".
    iPoseProof (run_keyed_known runtime receiver key valid source (entry api)
      p q x k w out after Hvalid Hknown with "Hapi Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H". iDestruct "H" as (r Hv ->) "H". by iFrame.
  Qed.
End ScalarKey.
