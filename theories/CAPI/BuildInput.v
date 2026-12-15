From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text.
From SnakeEyes.Iris Require Import Contract Effects BuildInput.
From SnakeEyes.CAPI Require Import Forward Binary Reference ObjectCall CString Vararg.
Require SnakeEyes.CAPI.VaList.
Local Open Scope list_scope.

Definition format_arg := (loc * Qp)%type.
Definition build_call (api : loc) (a : format_arg * list val) :=
  Call (Val api) (Val a.1.1 :: (Val <$> a.2)).
Definition cursor_call (api : loc) (a : format_arg * loc) :=
  call_pair api a.1.1 a.2.
Definition params (fmt : var_name) names kinds :=
  (fmt,PtrOp) :: parameters names kinds.

Section Build.
  Context `{!refinedcG Σ} {W O E X D : Type}.
  Variable spell : X -> text.
  Variable extra : D -> X -> list VaList.argument.
  Variable data : D -> X -> iProp Σ.
  Variable action : X -> effect W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.

  Definition format (f : format_arg) x := cstring_fraction f.1 f.2 (spell x).

  (* The actual argument stream is shared by the fixed call proof
     and the V entry. Only the V entry owns a physical cursor. *)
  Definition supplied kinds (a : list val * D) x :=
    (⌜classify <$> extra a.2 x = kinds ∧ Forall2 denotes a.1 (extra a.2 x)⌝ ∗ data a.2 x)%I.

  Definition direct kinds api :=
    spec runtime format (supplied kinds) action
      (object_binding owned (λ a, build_call api (a.1,a.2.1))).

  Lemma wp_forward_input kinds fmt names client api :
    length names = length kinds -> forwards (params fmt names kinds) api ->
    fntbl_entry client (forwarder (params fmt names kinds) api) -∗
    direct kinds api -∗ direct kinds client.
  Proof.
    iIntros (Hlen Hfwd) "#Hfn #Hapi !>". iIntros (f [vs d] x w) "Hf Hvs Hw".
    iDestruct "Hvs" as "[%Ht Hd]". destruct Ht as [Hkind Htypes].
    iPoseProof ("Hapi" $! f (vs,d) x w with "Hf [Hd] Hw") as "H"; first by iFrame.
    iApply (wp_forward (params fmt names kinds) client api (val_of_loc f.1 :: vs) with "Hfn H");
      first done.
    constructor; first apply pointer_arg. by eapply all_typed; eauto.
  Qed.

  Lemma wp_build kinds api f vs d x w :
    classify <$> extra d x = kinds -> Forall2 denotes vs (extra d x) ->
    direct kinds api -∗ format f x -∗ data d x -∗ runtime w None -∗
    WP build_call api (f,vs) {{ v, format f x ∗ data d x ∗ object_post runtime owned (action x w) v }}.
  Proof.
    iIntros (Hk Hargs) "#Hapi Hf Hd Hw".
    iPoseProof ("Hapi" $! f (vs,d) x w with "Hf [Hd] Hw") as "H"; first by iFrame.
    iEval (rewrite -object_resources_equiv) in "H".
    iApply (wp_wand with "H"). iIntros (v) "[[$ H] $]".
    by iDestruct "H" as "[_ $]".
  Qed.

  Variable project : VaList.projection Σ.

  Definition cursor (p : loc * D) x := (VaList.active project p.1 (extra p.2 x) ∗ data p.2 x)%I.
  Definition va_api api :=
    spec runtime format cursor action (object_binding owned (λ a, cursor_call api (a.1,a.2.1))).

  Lemma wp_forward_cursor fmt values client api :
    forwards [(fmt,PtrOp);(values,PtrOp)] api ->
    fntbl_entry client (forwarder [(fmt,PtrOp);(values,PtrOp)] api) -∗
    va_api api -∗ va_api client.
  Proof.
    iIntros (Hfwd) "#Hfn #Hapi !>". iIntros (f p x w) "Hf Hv Hw".
    iApply (wp_forward [(fmt,PtrOp);(values,PtrOp)] client api
      [val_of_loc f.1;val_of_loc p.1] with "Hfn"); first done.
    - constructor; first apply pointer_arg. constructor; [apply pointer_arg|done].
    - by iApply ("Hapi" with "Hf Hv Hw").
  Qed.

  Lemma wp_cursor api f p d x w :
    va_api api -∗ format f x -∗ VaList.active project p (extra d x) -∗
    data d x -∗ runtime w None -∗
    WP cursor_call api (f,p) {{ v, format f x ∗ VaList.active project p (extra d x) ∗
      data d x ∗ object_post runtime owned (action x w) v }}.
  Proof.
    iIntros "#Hapi Hf Hp Hd Hw".
    iPoseProof ("Hapi" $! f (p,d) x w with "Hf [Hp Hd] Hw") as "H"; first by iFrame.
    iEval (rewrite -object_resources_equiv) in "H".
    iApply (wp_wand with "H"). by iIntros (v) "[[$ [$ $]] $]".
  Qed.
End Build.
