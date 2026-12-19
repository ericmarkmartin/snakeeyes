From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Objects Errors ExceptionFields CacheProgram ContextEdge.
From SnakeEyes.Iris Require Import Ownership OperatorPhase CountedTransition
  RegisteredReply RegisteredRoots RegisteredContext ContextField.
From SnakeEyes.CAPI Require Import Unary Reference HandleTable HandleDrop ExceptionFields.
Require SnakeEyes.CAPI.ExceptionSlot.

(* The older context vocabulary is kept directly unfoldable. Its
   derived rules use ExceptionSlot at [Link ContextLink]. *)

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
  Variable tab : table Id.
  Variable physical : W -> gmultiset Id -> option Id -> iProp Σ.
  Variable physical_ref : Id -> iProp Σ.
  Local Notation src := (owner site).
  Local Notation ptr := (address tab src).
  Local Notation field := (Link ContextLink).
  Local Notation get := (Iris.ContextField.context site m).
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
        ∃ t,⌜replace m field src value w err t⌝ ∗ state t rs err }})%I.

  Definition getter api :=
    (□ ∀ w rs err,⌜eligible w⌝ -∗ reading api w rs err)%I.
  Definition setter api :=
    (□ ∀ w rs err value v,⌜eligible w⌝ -∗ writing api w rs err value v)%I.

  Lemma split_input w rs err value v :
    state w rs err -∗ optional_ref owned value v -∗
    ⌜rs = register (without_root rs value) value⌝.
  Proof.
    exact (ExceptionSlot.split_input γ η site m field tab physical physical_ref w rs err value v).
  Qed.

  (* Hide the count at the existing Stable ABI interface. The raw
     pointer remains the exact getter result or setter argument. *)
  Theorem getter_api api :
    identifies site m -> getter api -∗ getter_spec m visible receiver owned field api.
  Proof. exact (ExceptionSlot.getter_api γ η site m field tab physical physical_ref api). Qed.

  Theorem setter_api api :
    identifies site m -> setter api -∗ set_link_spec m visible receiver owned ContextLink api.
  Proof.
    exact (ExceptionSlot.setter_api γ η site m field tab physical physical_ref api
      ContextLink eq_refl).
  Qed.
End Counted.
