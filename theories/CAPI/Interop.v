From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Interop.
From SnakeEyes.Iris Require Import Contract Adoption Interop NativeCall.
From SnakeEyes.CAPI Require Import Unary Binding Reference CFunctions.

Section One.
  Context `{!refinedcG Σ} {W Id E Frame Native : Type}.
  Variable m : call_semantics W Id E Frame Native.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> Id -> iProp Σ.
  Local Notation hold := (held pointer_value owned).

  Lemma handle_equiv x : hold x ⊣⊢ ∃ p, reference owned p x.
  Proof.
    iSplit.
    - iIntros "H". iDestruct "H" as (v p [_ Hnz]) "Hp". iExists p. by iFrame.
    - iIntros "H". iDestruct "H" as (p Hnz) "Hp". iExists (val_of_loc p), p.
      iFrame. iPureIntro. split; [apply val_to_of_loc|done].
  Qed.

  Definition meth_o (s : val) fn :=
    native_one runtime pointer_value owned (reference owned) s
      (projected_binding (callback_call fn) id).

  (* The binding borrows one owned input as the argument of a native
     callback. It passes the actual C result to the adoption rule. *)
  Theorem from_meth_o live address implementation k bound s fn :
    (forall f xs w, resolve m f xs w = NativeEntry k ->
      borrowed live address w bound s) ->
    unary_entry m (NativeEntry k) (implementation bound) ->
    callback_api runtime owned owned live address implementation fn -∗
    body_spec m runtime hold (NativeEntry k) (meth_o s fn).
  Proof.
    intros Hself Hentry.
    exact (from_callback m runtime pointer_value owned (reference owned) s
      (projected_binding (callback_call fn) id) (borrowed live address)
      implementation k bound handle_equiv Hself Hentry).
  Qed.

  Corollary from_unbound live address implementation k fn :
    unary_entry m (NativeEntry k) (implementation None) ->
    callback_api runtime owned owned live address implementation fn -∗
    body_spec m runtime hold (NativeEntry k) (meth_o (val_of_loc NULL_loc) fn).
  Proof.
    intros Hentry. apply (from_meth_o _ _ _ _ None); last done.
    intros. by apply val_to_of_loc.
  Qed.
End One.
