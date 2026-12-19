From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Objects Errors ExceptionFields CacheProgram ContextEdge.
From SnakeEyes.Iris Require Import Ownership OperatorPhase CountedTransition
  RegisteredReply RegisteredRoots RegisteredContext ExceptionSlot.
From SnakeEyes.CAPI Require Import Unary Reference HandleTable HandleDrop ExceptionFields.

(* The exact counted rules separate implementation storage and
   per-handle permissions. The latter need not give direct access to
   any object fields. A receiver contributes an independent loan even
   when a setter steals another occurrence of the same object. *)
Section Counted.
  Context {W : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable site : context_site Id.
  Variable m : field_model W Id Id.
  Variable f : Runtime.ExceptionFields.field.
  Variable tab : table Id.
  Variable physical : W -> gmultiset Id -> option Id -> iProp Σ.
  Variable physical_ref : Id -> iProp Σ.
  Local Notation src := (owner site).
  Local Notation ptr := (address tab src).
  Local Notation get := (Iris.ExceptionSlot.value site m f).
  Local Notation eligible w := (instance_of (view m) w src = Some src).

  Definition owned p x :=
    (⌜p = address tab x⌝ ∗ root γ x ∗ physical_ref x)%I.
  Definition receiver p x := (⌜x = src⌝ ∗ owned p x)%I.
  Definition state w rs err :=
    (storage γ η site get w rs err ∗ physical w rs err)%I.
  Definition visible w err := (∃ rs,state w rs err)%I.

  Definition reading api w rs err :=
    (owned ptr src -∗ state w rs err -∗
      WP call_ptr api ptr {{ v,owned ptr src ∗ optional_ref owned (get w) v ∗
        state w (register rs (get w)) err }})%I.

  Definition writing (api : loc) w rs err value (v : val) :=
    (owned ptr src -∗ optional_ref owned value v -∗ state w (register rs value) err -∗
      WP Call (Val api) [Val ptr; Val v] {{ _,owned ptr src ∗
        ∃ t,⌜replace m f src value w err t⌝ ∗ state t rs err }})%I.

  Definition getter api :=
    (□ ∀ w rs err,⌜eligible w⌝ -∗ reading api w rs err)%I.
  Definition setter api :=
    (□ ∀ w rs err value v,⌜eligible w⌝ -∗ writing api w rs err value v)%I.

  Lemma split_input w rs err value v :
    state w rs err -∗ optional_ref owned value v -∗
    ⌜rs = register (without_root rs value) value⌝.
  Proof.
    iIntros "[[Hw _] _] Hv".
    destruct value as [x|]; last done.
    iDestruct "Hv" as (p Hp) "(_ & Hx & _)".
    by iApply (registered_extra γ _ η w rs err (Some x) with "Hw Hx").
  Qed.

  (* Hide the count at the existing Stable ABI interface. The raw
     pointer remains the exact getter result or setter argument. *)
  Theorem getter_api api :
    identifies site m -> getter api -∗ getter_spec m visible receiver owned f api.
  Proof.
    intros Hid. iIntros "#Hread !>" (p x e w err Hx) "[-> [%Hp Hr]] Hw".
    specialize (Hid w e Hx). subst e p.
    iDestruct "Hw" as (rs) "Hw".
    iPoseProof ("Hread" $! w rs err with "[//] [Hr] Hw") as "H"; first by iFrame.
    iApply (wp_wand with "H"). iIntros (v) "(Hr & $ & Hw)".
    iSplitL "Hr"; first by iFrame. by iExists _.
  Qed.

  Theorem setter_api api k :
    f = Link k -> identifies site m -> setter api -∗ set_link_spec m visible receiver owned k api.
  Proof.
    intros Hlink Hid. iIntros "#Hwrite !>" (p v x e value w err Hx) "[-> [%Hp Hr]] Hv Hw".
    specialize (Hid w e Hx). subst e p.
    iDestruct "Hw" as (rs) "Hw".
    iDestruct (split_input with "Hw Hv") as %Heq.
    remember (without_root rs value) as base eqn:Hbase. clear Hbase. subst rs.
    iPoseProof ("Hwrite" $! w base err value v with "[//] [Hr] Hv Hw") as "H"; first by iFrame.
    iApply (wp_wand with "H"). iIntros (_) "[Hr H]".
    iDestruct "H" as (t Hstep) "Hw". iSplitL "Hr"; first by iFrame.
    iExists t. iSplit; first by rewrite -Hlink. by iExists base.
  Qed.
End Counted.
