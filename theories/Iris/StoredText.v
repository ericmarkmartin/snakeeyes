From Stdlib Require Import List Bool ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed Text StoredText.
From SnakeEyes.Iris Require Import Contract.
Require SnakeEyes.Iris.Text.
Local Open Scope Z_scope.

Section StoredText.
  Context {Σ : gFunctors} {W O E H I B : Type}.
  Variable model : text_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable index : I -> Z -> Prop.
  Variable terminated buffer : B -> text -> iProp Σ.
  Local Notation argument := (Iris.Text.argument model receiver).

  Definition stored_bytes_spec (mode : W -> O -> text_storage)
      (ascii : bool) (entry : binding Σ (H * B) Z) : iProp Σ :=
    (□ ∀ p q x s bytes w, ⌜ascii = true -> Forall (λ n, n < 128) bytes⌝ -∗
      argument p w x s -∗ terminated q bytes -∗ runtime w None -∗
      run entry (p,q) (λ r, receiver p x ∗ terminated q bytes ∗
        ⌜r = stored_query model mode ascii w x s bytes⌝ ∗ runtime w None))%I.

  Definition stored_sized_spec (mode : W -> O -> text_storage)
      (entry : binding Σ (H * B * I) Z) : iProp Σ :=
    (□ ∀ p q i x s bytes w, ⌜index i (character_count bytes)⌝ -∗
      argument p w x s -∗ buffer q bytes -∗ runtime w None -∗
      run entry (p,q,i) (λ r, receiver p x ∗ buffer q bytes ∗
        ⌜r = stored_query model mode false w x s bytes⌝ ∗ runtime w None))%I.

  Lemma stored_bytes_canonical ascii entry :
    stored_bytes_spec (canonical_mode model) ascii entry ⊣⊢
    Iris.Text.bytes_spec model runtime receiver terminated ascii entry.
  Proof.
    iSplit; iIntros "#Hspec !>" (p q x s bytes w Hbytes) "[Hp %Hx] Hq Hw".
    - iPoseProof ("Hspec" $! p q x s bytes w with "[] [$Hp] Hq Hw") as "Hrun"; [done|done|].
      by rewrite (stored_query_canonical model ascii w x s bytes Hx).
    - rewrite (stored_query_canonical model ascii w x s bytes Hx).
      iApply ("Hspec" with "[] [$Hp] Hq Hw"); done.
  Qed.

  Lemma stored_sized_canonical entry :
    stored_sized_spec (canonical_mode model) entry ⊣⊢
    Iris.Text.sized_spec model runtime receiver index buffer entry.
  Proof.
    iSplit; iIntros "#Hspec !>" (p q i x s bytes w Hi) "[Hp %Hx] Hq Hw".
    - iPoseProof ("Hspec" $! p q i x s bytes w with "[] [$Hp] Hq Hw") as "Hrun"; [done|done|].
      by rewrite (stored_query_canonical model false w x s bytes Hx).
    - rewrite (stored_query_canonical model false w x s bytes Hx).
      iApply ("Hspec" with "[] [$Hp] Hq Hw"); done.
  Qed.
End StoredText.
