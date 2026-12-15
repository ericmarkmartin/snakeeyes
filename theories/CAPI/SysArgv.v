From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text WideText SysArgv.
From SnakeEyes.Iris Require Import Contract SysArgv.
From SnakeEyes.CAPI Require Import Binding PointerArray WideText.

Section Storage.
  Context `{!refinedcG Σ}.

  Definition wide_string (p : loc) q (s : text) : iProp Σ :=
    (⌜p.2 ≠ 0 ∧ has_layout_loc p (it_layout i32) ∧ Forall (λ c, c ∈ i32 ∧ c ≠ 0) s⌝ ∗
      p ↦{q} units Wide (terminated s))%I.

  (* Fractions protect both the vector and the complete strings,
     including their terminators. Aliases can use separate shares. *)
  Definition wide_array p q (input : list text) : iProp Σ :=
    (∃ ps, pointer_array p q ps ∗
      [∗ list] h; s ∈ ps; input, wide_string h q s)%I.

  Lemma wide_array_bounds p q input :
    input <> [] -> wide_array p q input -∗ loc_in_bounds p (ly_size (void*) * length input).
  Proof.
    iIntros (Hnonempty) "H". iDestruct "H" as (ps) "[Harray Hstrings]".
    iDestruct (big_sepL2_length with "Hstrings") as %Hlength. rewrite -Hlength.
    iApply (pointer_array_bounds with "Harray").
    destruct ps, input; simpl in *; congruence.
  Qed.

  Definition arguments (p : loc * Qp) n input : iProp Σ :=
    if decide (n < 1 ∨ p.1 = NULL_loc) then ⌜input = []⌝%I
    else (⌜Z.of_nat (length input) = n⌝ ∗ wide_array p.1 p.2 input)%I.
End Storage.

Definition default_call (api : loc) (a : val * (loc * Qp)) :=
  Call (Val api) [Val a.1; Val a.2.1].
Definition explicit_call (api : loc) (a : val * (loc * Qp) * val) :=
  Call (Val api) [Val a.1.1; Val a.1.2.1; Val a.2].

Section Arguments.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable m : argv_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Local Notation integer := (λ v n, val_to_Z v i32 = Some n).

  Definition default_api api := default_spec m runtime integer arguments
    (projected_binding (default_call api) (λ _, tt)).

  Definition explicit_api api := explicit_spec m runtime integer arguments
    (projected_binding (explicit_call api) (λ _, tt)).

  Lemma wp_reset_call api w :
    returning m (Explicit false) [] w ->
    explicit_api api -∗ runtime w None -∗
    WP Call (Val api) [Val (i2v 0 i32); Val NULL_loc; Val (i2v 0 i32)]
      {{ _, ∃ after, ⌜install m [] w (Returned tt) after⌝ ∗ runtime after None }}.
  Proof.
    iIntros (Hsafe) "Hapi Hw".
    by iApply (run_reset m runtime integer arguments
      (projected_binding (explicit_call api) (λ _, tt))
      (i2v 0 i32) (NULL_loc,1%Qp) w eq_refl Hsafe with "Hapi [] Hw").
  Qed.
End Arguments.
