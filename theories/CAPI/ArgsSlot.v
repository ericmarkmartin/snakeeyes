From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Objects Errors ExceptionFields ContextEdge.
From SnakeEyes.Iris Require Import Ownership.
Require SnakeEyes.Iris.ExceptionSlot.
From SnakeEyes.CAPI Require Import Binary Reference Binding HandleTable ExceptionFields.
Require SnakeEyes.CAPI.ExceptionSlot.

(* The setter takes a borrowed, non-null object. Physical handle
   obligations are distinct even on assignment of the currently stored
   tuple. The old tuple can run cleanup before the call returns. *)
Section Args.
  Context {W : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable site : context_site Id.
  Variable m : field_model W Id Id.
  Variable tab : table Id.
  Variable physical : W -> gmultiset Id -> option Id -> iProp Σ.
  Variable physical_ref : Id -> iProp Σ.
  Local Notation src := (owner site).
  Local Notation ptr := (address tab src).
  Local Notation recv := (ExceptionSlot.receiver γ site tab physical_ref).
  Local Notation own := (ExceptionSlot.owned γ tab physical_ref).
  Local Notation state := (ExceptionSlot.state γ η site m Args physical).
  Local Notation visible := (ExceptionSlot.visible γ η site m Args physical).
  Local Notation instance w x := (instance_of (view m) w x).

  Definition writing api w rs err x :=
    (own ptr src -∗ own (address tab x) x -∗ state w rs err -∗
      WP call_pair api ptr (address tab x) {{ _,own ptr src ∗ own (address tab x) x ∗
        ∃ t,⌜replace m Args src (Some x) w err t⌝ ∗ state t rs err }})%I.

  Definition setter api :=
    (□ ∀ w rs err x,⌜instance w src = Some src⌝ -∗ writing api w rs err x)%I.

  Theorem focused_api api :
    Iris.ExceptionSlot.identifies site m -> setter api -∗
      Iris.ExceptionFields.set_args_spec m visible recv (live_argument own)
        (projected_binding (pair_call api) (λ _,tt)).
  Proof.
    intros Hid. iIntros "#Hapi !>" (p q x e v w err Hx)
      "[-> [%Hp Hr]] [_ [%Hq Hv]] Hw".
    specialize (Hid w e Hx). subst e p q.
    iDestruct "Hw" as (rs) "Hw".
    iPoseProof ("Hapi" $! w rs err v with "[//] [Hr] [Hv] Hw") as "H"; [by iFrame|by iFrame|].
    iApply (wp_wand with "H"). iIntros (_) "(Hr & Hv & H)".
    iDestruct "H" as (t Hstep) "Hw".
    iSplitL "Hr"; first by iFrame.
    iSplitL "Hv"; first by iSplit; [iPureIntro; apply nonnull|].
    iExists t. iSplit; first done. by iExists rs.
  Qed.

  Theorem setter_api api :
    (∀ w x e,instance w x = Some e -> x = src ∧ e = src) ->
    setter api -∗ set_args_spec m visible own api.
  Proof.
    intros Honly. have Hid : Iris.ExceptionSlot.identifies site m.
    { intros w e Hx. exact (proj2 (Honly _ _ _ Hx)). }
    iIntros "Hapi". iPoseProof (focused_api _ Hid with "Hapi") as "#H".
    iIntros "!>" (p q x e v w err Hx) "Hp Hq Hw".
    iPoseProof ("H" $! p q x e v w err with "[//] [Hp] Hq Hw") as "Hcall".
    { iFrame. iPureIntro. by apply (proj1 (Honly _ _ _ Hx)). }
    iApply (wp_wand with "Hcall"). by iIntros (_) "[[_ $] $]".
  Qed.
End Args.
