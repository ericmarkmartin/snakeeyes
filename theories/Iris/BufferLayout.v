From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Ssize BufferLayout BufferFormat.
From SnakeEyes.Iris Require Import Contract.

Section Layout.
  Context {Σ : gFunctors} {P N : Type}.
  Variable limit : Z.
  Variable integer character : N -> Z -> Prop.
  Variable view : P -> P -> geometry -> iProp Σ.
  Variable numbers written : P -> list Z -> iProp Σ.
  Variable space : P -> nat -> iProp Σ.
  Variable walk : P -> list motion -> P -> iProp Σ.

  Definition strides_spec (entry : binding Σ (N * P * P * N * N) unit) : iProp Σ :=
    (□ ∀ nd p q size tag axes width order,
       ⌜integer nd (Z.of_nat (length axes)) ∧ integer size width ∧ character tag order ∧
         fill_allowed limit order width axes⌝ -∗
       numbers p axes -∗ space q (length axes) -∗
       run entry (nd,p,q,size,tag) (λ _, numbers p axes ∗ written q (fill order width axes)))%I.

  Definition contiguous_spec (entry : binding Σ (P * N) bool) : iProp Σ :=
    (□ ∀ p tag order base g, ⌜character tag order ∧ valid_geometry g⌝ -∗
       view p base g -∗ run entry (p,tag) (λ b, ⌜b = contiguous order g⌝ ∗ view p base g))%I.

  (* The path grants permission to follow indirect pointers. Access
     to any byte at the resulting address is a separate obligation. *)
  Definition pointer_spec (entry : binding Σ (P * P) P) : iProp Σ :=
    (□ ∀ p q g base indices target,
       ⌜valid_indices limit g indices⌝ -∗ view p base g -∗ numbers q indices -∗
       walk base (moves g indices) target -∗
       run entry (p,q) (λ r, ⌜r = target⌝ ∗ view p base g ∗ numbers q indices ∗
                               walk base (moves g indices) target))%I.

  Lemma packed_test entry p tag order base width axes :
    character tag any_order -> (order = c_order ∨ order = f_order) ->
    (0 < width)%Z -> Forall (λ n, (0 <= n)%Z) axes ->
    contiguous_spec entry -∗ view p base (packed order width axes) -∗
    run entry (p,tag) (λ b, ⌜b = true⌝ ∗ view p base (packed order width axes))%I.
  Proof.
    iIntros (Htag Horder Hw Haxes) "#Hentry Hview".
    iPoseProof ("Hentry" $! p tag any_order base _ with "[] Hview") as "Hrun".
    { iPureIntro. split; [done|by apply packed_valid]. }
    iApply (run_wand with "Hrun"). iIntros (b) "[%Hb Hview]". subst b. rewrite (proj2 (packed_contiguous order width axes Horder)).
    by iFrame.
  Qed.
End Layout.

Definition format_spec {Σ : gFunctors} {W O E P : Type}
    (m : format_model W O E) (limit : Z) (runtime : W -> option E -> iProp Σ)
    (format : P -> list Z -> iProp Σ) (entry : binding Σ P (api_result (py_ssize_t limit) E)) :=
  unary_spec runtime format (format_size m limit) entry.
