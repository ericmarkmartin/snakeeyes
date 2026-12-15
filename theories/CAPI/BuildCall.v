From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Effects BuildCall.
From SnakeEyes.CAPI Require Import Forward Reference ObjectCall BuildInput Vararg.
Require SnakeEyes.CAPI.VaList.
Local Open Scope list_scope.

Section Calls.
  Context `{!refinedcG Σ} {W O E X : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable fmt : format_arg -> X -> iProp Σ.
  Variable args : X -> list VaList.argument.
  Variable before after : X -> iProp Σ.
  Variable action : X -> effect W O E.

  Definition physical kinds (vs : list val) x : iProp Σ :=
    ⌜classify <$> args x = kinds ∧ Forall2 denotes vs (args x)⌝%I.

  Definition direct kinds api :=
    spec runtime fmt (physical kinds) before after action
      (object_binding owned (build_call api)).

  Lemma wp_forward_direct kinds name names client api :
    length names = length kinds -> forwards (params name names kinds) api ->
    fntbl_entry client (forwarder (params name names kinds) api) -∗
    direct kinds api -∗ direct kinds client.
  Proof.
    iIntros (Hlen Hforward) "#Hfn #Hapi !>". iIntros (f vs x w) "Hf %Hvs Hin Hw".
    iApply (wp_forward (params name names kinds) client api (val_of_loc f.1 :: vs)
      with "Hfn"); first done.
    - destruct Hvs as [Hshape Htypes]. constructor; first apply pointer_arg.
      by eapply all_typed; eauto.
    - by iApply ("Hapi" $! f vs x w with "Hf [//] Hin Hw").
  Qed.

  Lemma wp_direct kinds api f vs x w :
    classify <$> args x = kinds -> Forall2 denotes vs (args x) ->
    direct kinds api -∗ fmt f x -∗ before x -∗ runtime w None -∗
    WP build_call api (f,vs) {{ v,
      fmt f x ∗ after x ∗ object_post runtime owned (action x w) v }}.
  Proof.
    iIntros (Hk Ha) "#Hapi Hf Hin Hw".
    iPoseProof ("Hapi" $! f vs x w with "Hf [] Hin Hw") as "H"; first done.
    iEval (rewrite -object_resources_equiv) in "H".
    iApply (wp_wand with "H"). by iIntros (v) "[[$ [_ $]] $]".
  Qed.

  Variable project : VaList.projection Σ.
  Definition cursor p x := VaList.active project p (args x).
  Definition via_copy api :=
    spec runtime fmt cursor before after action
      (object_binding owned (cursor_call api)).

  Lemma wp_forward_copy name values client api :
    forwards [(name,PtrOp);(values,PtrOp)] api ->
    fntbl_entry client (forwarder [(name,PtrOp);(values,PtrOp)] api) -∗
    via_copy api -∗ via_copy client.
  Proof.
    iIntros (Hforward) "#Hfn #Hapi !>". iIntros (f p x w) "Hf Hp Hin Hw".
    iApply (wp_forward [(name,PtrOp);(values,PtrOp)] client api
      [val_of_loc f.1;val_of_loc p] with "Hfn"); first done.
    - check_arguments.
    - by iApply ("Hapi" with "Hf Hp Hin Hw").
  Qed.

  Lemma wp_copy api f p x w :
    via_copy api -∗ fmt f x -∗ cursor p x -∗ before x -∗ runtime w None -∗
    WP cursor_call api (f,p) {{ v, fmt f x ∗ cursor p x ∗ after x ∗
      object_post runtime owned (action x w) v }}.
  Proof.
    iIntros "#Hapi Hf Hp Hin Hw".
    iPoseProof ("Hapi" with "Hf Hp Hin Hw") as "H".
    iEval (rewrite -object_resources_equiv) in "H".
    iApply (wp_wand with "H"). by iIntros (v) "[[$ [$ $]] $]".
  Qed.
End Calls.
