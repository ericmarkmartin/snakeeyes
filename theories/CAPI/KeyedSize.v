From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Length ContainerSize KeyedSize.
From SnakeEyes.Iris Require Import Contract Keyed KeyedSize.
From SnakeEyes.CAPI Require Import Unary Binary Binding Keyed Size ContainerSize.

Section Calls.
  Context `{!refinedcG Σ} {W O K A E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receive : loc -> O -> iProp Σ.
  Variable argument : loc -> K -> iProp Σ.
  Variable valid : W -> O -> K -> Prop.
  Variable view : container_view W O (max_int ssize_t).
  Variable kind : container_kind.
  Variable action : O -> K -> effect W A E.
  Variable encode : A -> Z.

  Definition measured_post p q x key w v : iProp Σ :=
    (∃ out after, ⌜size_encoding v out⌝ ∗ ⌜measure view kind action x key w out after⌝ ∗
      receive p x ∗ argument q key ∗ runtime after (pending out))%I.

  Lemma wp_measure_calls update count p q x key w :
    valid w x key -> measurable view kind action x key w ->
    keyed_spec runtime receive argument valid action (int_binding encode (key_expr update)) -∗
    container_size_spec view runtime receive kind count -∗
    receive p x -∗ argument q key -∗ runtime w None -∗
    WP call_pair update p q {{ v, ∃ out : api_result A E,
      ⌜val_to_Z v i32 = Some (encode_result encode (-1) out).1⌝ ∗
      match out with
      | Returned _ => WP call_ptr count p {{ measured_post p q x key w }}
      | Raised _ => measured_post p q x key w (i2v (-1) ssize_t)
      end }}.
  Proof.
    intros Hvalid Hsize. rewrite container_size_spec_equiv.
    iIntros "Hupdate Hcount Hp Hq Hw".
    iPoseProof (implement_measure runtime receive argument valid view kind action
      (int_binding encode (key_expr update)) (container_binding count)
      with "Hupdate Hcount") as "#Hmeasure".
    iPoseProof ("Hmeasure" $! p q x key w with "[] Hp Hq Hw") as "H".
    { iPureIntro. by split. }
    iApply (wp_wand with "H"). iIntros (v) "H". iDestruct "H" as (out Hv) "H".
    iExists out. iSplit; first done. destruct out as [reply|e].
    - iApply (wp_wand with "H"). iIntros (value) "H".
      iDestruct "H" as (n Hn after Hstep) "[[Hp Hq] Hw]".
      iExists (Returned n),after. by iFrame.
    - iDestruct "H" as (after Hstep) "[[Hp Hq] Hw]".
      iExists (Raised e),after. by iFrame.
  Qed.
End Calls.
