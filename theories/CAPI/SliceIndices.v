From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result SliceIndices.
From SnakeEyes.Iris Require Import Contract SliceIndices.
From SnakeEyes.CAPI Require Import Binding Status.

Definition index_value v n := val_to_Z v ssize_t = Some n.

Section Slots.
  Context `{!refinedcG Σ}.

  Definition number (p : loc) n : iProp Σ :=
    (∃ v, ⌜has_layout_loc p (it_layout ssize_t) ∧ index_value v n⌝ ∗ p ↦ v)%I.

  Definition output (p : loc) (old : val) (written : option Z) : iProp Σ :=
    match written with
    | None => (⌜has_layout_val old (it_layout ssize_t) ∧ has_layout_loc p (it_layout ssize_t)⌝ ∗
               p ↦ old)%I
    | Some n => number p n
    end.

  Lemma number_layout p n : number p n -∗ p ↦|it_layout ssize_t|.
  Proof.
    iDestruct 1 as (v [Hp Hv]) "Hv". iExists v. iFrame. iPureIntro.
    split; [exact (val_to_Z_length _ _ _ Hv)|done].
  Qed.

  Lemma output_layout p old written : output p old written -∗ p ↦|it_layout ssize_t|.
  Proof.
    destruct written; first by iApply number_layout.
    iIntros "[%H Hp]". iExists old. by iFrame.
  Qed.

  Definition adjust_api (api : loc) :=
    adjust_spec (max_int ssize_t) index_value number
      (caesium_binding (λ a : val * loc * loc * val, Call (Val api)
        [Val a.1.1.1; Val a.1.1.2; Val a.1.2; Val a.2]) index_value).
End Slots.

Definition pointers (p : triple loc) :=
  [Val (start p); Val (stop p); Val (step p)].

Section Indices.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : indices_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Definition unpack_api (api : loc) :=
    unpack_spec model (max_int ssize_t) runtime receiver output
      (int_binding status_code (λ a : loc * triple loc,
        Call (Val api) (Val a.1 :: pointers a.2))).

  Definition extended_api (api : loc) :=
    extended_spec model (max_int ssize_t) runtime receiver index_value output
      (int_binding status_code (λ a : loc * val * triple loc * loc,
        Call (Val api) (Val a.1.1.1 :: Val a.1.1.2 :: pointers a.1.2 ++ [Val a.2]))).

  Definition legacy_api (api : loc) :=
    legacy_spec model (max_int ssize_t) runtime receiver index_value output
      (caesium_binding (λ a : loc * val * triple loc,
        Call (Val api) (Val a.1.1 :: Val a.1.2 :: pointers a.2))
        (λ v (ok : bool), val_to_Z v i32 = Some (if ok then 0 else -1))).
End Indices.
