From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeWitness.

Local Open Scope Z_scope.

(* All results below are witnesses for the original Caesium operators.
   The pointer comparison fragment only needs a right-hand null. *)
Definition null_test (l : loc) (hs : heap_state) :
    checked (λ b, heap_loc_eq l NULL_loc hs = Some b).
Proof.
  destruct (bounds l hs) as [_ H|].
  - exact (Accepted false (heap_loc_eq_alloc_NULL _ _ H)).
  - destruct l as [[|p|] a]; [|exact Rejected|].
    + destruct (decide (a = 0)) as [Ha|]; last exact Rejected.
      refine (Accepted true _). subst a. apply heap_loc_eq_NULL_NULL.
    + refine (Accepted false _). by apply heap_loc_eq_fnptr_NULL.
Defined.

Definition branch (ot : op_type) v hs :
    checked (λ b, cast_to_bool ot v hs = Some b).
Proof.
  destruct ot as [|it| |sl ots|ly]; [ | | |exact Rejected|exact Rejected].
  - destruct (val_to_bool v) as [b|] eqn:H; last exact Rejected.
    exact (Accepted b H).
  - destruct (val_to_Z v it) as [n|] eqn:H; last exact Rejected.
    refine (Accepted (bool_decide (n ≠ 0)) _). by rewrite /cast_to_bool H.
  - destruct (pointer v) as [l Hl|]; last exact Rejected.
    destruct (null_test l hs) as [b Hb|]; last exact Rejected.
    refine (Accepted (negb b) _). subst v. rewrite /cast_to_bool val_to_of_loc.
    by rewrite /= Hb.
Defined.

Definition unary (op : un_op) (ot : op_type) σ v :
    checked (eval_un_op op ot σ v).
Proof.
  destruct op as [| | |dst]; [exact Rejected|exact Rejected|exact Rejected|].
  destruct ot as [|it| |sl ots|ly]; [exact Rejected| | |exact Rejected|exact Rejected].
  - destruct dst as [|jt| | |]; [exact Rejected| |exact Rejected|exact Rejected|exact Rejected].
    destruct (val_to_Z v it) as [n|] eqn:H; last exact Rejected.
    destruct (val_of_Z n jt (val_to_byte_prov v)) as [v'|] eqn:Hr; last exact Rejected.
    exact (Accepted v' (CastOpII jt it σ v v' n H Hr)).
  - destruct dst; [exact Rejected|exact Rejected| |exact Rejected|exact Rejected].
    destruct (pointer v) as [l Hl|]; last exact Rejected.
    refine (Accepted v _). subst v. by eapply CastOpPP, val_to_of_loc.
Defined.

Definition arithmetic (op : bin_op) (it : int_type) (n m : Z) :=
  match op with
  | AddOp => Some (n + m)
  | SubOp => Some (n - m)
  | MulOp => Some (n * m)
  | DivOp => if bool_decide (m ≠ 0) then Some (n `quot` m) else None
  | ModOp => if bool_decide (m ≠ 0) then Some (n `rem` m) else None
  | AndOp => Some (Z.land n m)
  | OrOp => Some (Z.lor n m)
  | XorOp => Some (Z.lxor n m)
  | ShlOp => if bool_decide (0 ≤ n ∧ 0 ≤ m < bits_per_int it) then Some (n ≪ m) else None
  | ShrOp => if bool_decide (0 ≤ n ∧ 0 ≤ m < bits_per_int it) then Some (n ≫ m) else None
  | _ => None
  end.

Definition comparison (op : bin_op) (n m : Z) :=
  match op with
  | EqOp it => Some (bool_decide (n = m), it)
  | NeOp it => Some (bool_decide (n ≠ m), it)
  | LtOp it => Some (bool_decide (n < m), it)
  | GtOp it => Some (bool_decide (n > m), it)
  | LeOp it => Some (bool_decide (n ≤ m), it)
  | GeOp it => Some (bool_decide (n >= m), it)
  | _ => None
  end.

Definition integers op it jt σ x y :
    checked (eval_bin_op op (IntOp it) (IntOp jt) σ x y).
Proof.
  destruct (decide (it = jt)) as [Ht|]; last exact Rejected.
  destruct (val_to_Z x it) as [n|] eqn:Hx; last exact Rejected.
  destruct (val_to_Z y it) as [m|] eqn:Hy; last exact Rejected.
  destruct (arithmetic op it n m) as [z|] eqn:Hop.
  - destruct (val_of_Z (if it_signed it then z else z `mod` int_modulus it) it None)
      as [v|] eqn:Hv; last exact Rejected.
    refine (Accepted v _). subst jt. exact (ArithOpII _ _ _ _ _ _ _ _ _ Hop Hx Hy Hv).
  - destruct (comparison op n m) as [[b rt]|] eqn:Hcmp; last exact Rejected.
    refine (Accepted (i2v (bool_to_Z b) rt) _). subst jt.
    exact (RelOpII _ _ _ _ _ _ _ _ _ _ Hcmp Hx Hy (val_of_Z_bool _ _)).
Defined.

Definition offset (op : bin_op) it σ x y :
    checked (eval_bin_op op (IntOp it) PtrOp σ x y).
Proof.
  destruct (val_to_Z x it) as [n|] eqn:Hx; last exact Rejected.
  destruct (pointer y) as [l Hy|]; last exact Rejected.
  destruct op; try match goal with
    | |- checked (eval_bin_op (PtrOffsetOp _) _ _ _ _ _) => fail 1
    | |- checked (eval_bin_op (PtrNegOffsetOp _) _ _ _ _ _) => fail 1
    | _ => exact Rejected
    end.
  - destruct (bounds (l offset{ly}ₗ n) σ.(st_heap)) as [_ Hb|]; last exact Rejected.
    refine (Accepted (val_of_loc (l offset{ly}ₗ n)) _). subst y.
    exact (PtrOffsetOpIP _ _ _ n l ly it Hx (val_to_of_loc _) Hb).
  - destruct (bounds (l offset{ly}ₗ -n) σ.(st_heap)) as [_ Hb|]; last exact Rejected.
    refine (Accepted (val_of_loc (l offset{ly}ₗ -n)) _). subst y.
    exact (PtrNegOffsetOpIP _ _ _ n l ly it Hx (val_to_of_loc _) Hb).
Defined.

Definition compare_null op σ x y :
    checked (eval_bin_op op PtrOp PtrOp σ x y).
Proof.
  destruct (pointer x) as [l Hx|]; last exact Rejected.
  destruct (pointer y) as [[[|p|] a] Hy|]; [|exact Rejected|exact Rejected|exact Rejected].
  destruct (decide (a = 0)) as [Ha|]; last exact Rejected.
  destruct (null_test l σ.(st_heap)) as [e He|]; last exact Rejected.
  destruct (match op with
    | EqOp it => Some (e, it)
    | NeOp it => Some (negb e, it)
    | _ => None
    end) as [[b it]|] eqn:Hop; last exact Rejected.
  refine (Accepted (i2v (bool_to_Z b) it) _). subst x y a.
  exact (CmpOpPP _ _ _ l NULL_loc _ op e b it (val_to_of_loc _) (val_to_of_loc _) He
    Hop (val_of_Z_bool _ _)).
Defined.

Definition binary op ot1 ot2 σ x y : checked (eval_bin_op op ot1 ot2 σ x y) :=
  match ot1, ot2 with
  | IntOp it, IntOp jt => integers op it jt σ x y
  | IntOp it, PtrOp => offset op it σ x y
  | PtrOp, PtrOp => compare_null op σ x y
  | _, _ => Rejected
  end.
