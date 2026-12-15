From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Operators.
From SnakeEyes.Iris Require Import Contract.

Section Operators.
  Context {Σ : gFunctors} {W O H E S : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Local Notation result := (api_result O E).

  (* Argument tuples bundle independent loans. The two or three
     logical objects can coincide without identifying the loans. *)
  Definition binary_loans (pq : H * H) (xy : O * O) : iProp Σ :=
    (receiver pq.1 xy.1 ∗ receiver pq.2 xy.2)%I.
  Definition power_loans (pqr : H * H * H) (xyz : O * O * O) : iProp Σ :=
    (receiver pqr.1.1 xyz.1.1 ∗ receiver pqr.1.2 xyz.1.2 ∗ receiver pqr.2 xyz.2)%I.

  Variable model : operator_model W O S E.
  Variable powers : power_model W O S E.

  Definition binary_action request (xy : O * O) := binary_call model request xy.1 xy.2.
  Definition power_action how (xyz : O * O * O) := power_call powers how xyz.1.1 xyz.1.2 xyz.2.

  Definition generic_binary_spec request :=
    unary_spec runtime binary_loans (binary_action request).
  Definition generic_power_spec how :=
    unary_spec runtime power_loans (power_action how).

  Lemma run_binary request entry p q x y w (Φ : result -> iProp Σ) :
    generic_binary_spec request entry -∗ receiver p x -∗ receiver q y -∗ runtime w None -∗
    (∀ out after, ⌜binary_call model request x y w out after⌝ -∗
       receiver p x -∗ receiver q y -∗ runtime after (pending_error out) -∗ Φ out) -∗
    run entry (p,q) Φ.
  Proof.
    iIntros "Hentry Hp Hq Hw Hk".
    iApply (run_unary _ _ _ _ (p,q) (x,y) w with "Hentry [$Hp $Hq] Hw").
    iIntros (out after Hcall) "[Hp Hq] Hw". iApply ("Hk" with "[//] Hp Hq Hw").
  Qed.

  Lemma run_power how entry p q r x y z w (Φ : result -> iProp Σ) :
    generic_power_spec how entry -∗
    receiver p x -∗ receiver q y -∗ receiver r z -∗ runtime w None -∗
    (∀ out after, ⌜power_call powers how x y z w out after⌝ -∗
       receiver p x -∗ receiver q y -∗ receiver r z -∗
       runtime after (pending_error out) -∗ Φ out) -∗
    run entry (p,q,r) Φ.
  Proof.
    iIntros "Hentry Hp Hq Hr Hw Hk".
    iApply (run_unary _ _ _ _ (p,q,r) (x,y,z) w with "Hentry [$Hp $Hq $Hr] Hw").
    iIntros (out after Hcall) "(Hp & Hq & Hr) Hw".
    iApply ("Hk" with "[//] Hp Hq Hr Hw").
  Qed.
End Operators.
