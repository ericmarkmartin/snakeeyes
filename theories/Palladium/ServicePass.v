From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Length CodeNames.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ServiceUse.

Definition agrees_value {A} (value : option A) (actual : A) :=
  match value with None => True | Some expected => actual = expected end.

Lemma agrees_head {A} (x : A) known stack :
  Forall2 agrees_value (Some x :: known) stack ->
  ∃ rest, stack = x :: rest ∧ Forall2 agrees_value known rest.
Proof.
  intros H. apply Forall2_cons_inv_l in H as (y & rest & H & Ha & ->).
  change (y = x) in H. by exists rest; subst.
Qed.

Section Pass.
  Context {Id : Type}.
  Variable allow : service_use Id -> bool.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Local Notation scan := (service_scan table inputs).
  Local Notation enabled := (Forall (λ s, allow s = true)).

  Definition serviced stack code :=
    ∃ known uses, Forall2 agrees_value known stack ∧ scan code known = Some uses ∧ enabled uses.

  Lemma serviced_head stack op code :
    serviced stack (op::code) ->
    ∃ known here, Forall2 agrees_value known stack ∧ service_input op known = Some here ∧ enabled here.
  Proof.
    intros (known & uses & Hstack & Hscan & Hall).
    apply service_scan_cons in Hscan as (a & b & Ha & Hb & ->).
    apply Forall_app in Hall as [H _]. by exists known, a.
  Qed.

  Lemma serviced_next stack op code y :
    serviced stack (op::code) ->
    agrees_value (service_output table inputs op) y ->
    serviced (y :: drop (arity op) stack) code.
  Proof.
    intros (known & uses & Hstack & Hscan & Hall) Hvalue.
    apply service_scan_cons in Hscan as (a & b & Ha & Hb & ->).
    apply Forall_app in Hall as [_ H]. exists (updated_inputs table inputs op known), b.
    split; last done. constructor; first done. by apply Forall2_drop.
  Qed.

  Context {W : Type}.
  Variable api : expression_runtime W Id.
  Local Notation action api := (instruction_effect api table inputs).

  Lemma serviced_step op stack v w after :
    action api op stack w (Returned v) after ->
    agrees_value (service_output table inputs op) v.
  Proof.
    destruct op; try done.
    - change (option_effect (E:=Id) (inputs !! i) w (Returned v) after ->
        agrees_value (inputs !! i) v). destruct (inputs !! i); last done. by intros [[= ->] _].
    - change (option_effect (E:=Id) (ObjectValue <$> constants table !! i) w (Returned v) after ->
        agrees_value (ObjectValue <$> constants table !! i) v).
      destruct (constants table !! i); last done. by intros [[= ->] _].
    - change (option_effect (E:=Id) (ObjectValue <$> name_ids (name_literals table) !! i)
        w (Returned v) after ->
        agrees_value (ObjectValue <$> name_ids (name_literals table) !! i) v).
      destruct (name_ids (name_literals table) !! i); last done. by intros [[= ->] _].
    - by intros [[= ->] _].
  Qed.

  Lemma restricted_instruction op stack code :
    serviced stack (op :: code) ->
    action (restrict_runtime allow api) op stack = action api op stack.
  Proof.
    intros H. destruct (serviced_head _ _ _ H) as (known & here & Hstack & Hin & Hall).
    destruct op; try done.
    - destruct known as [|[[name|]|] known]; try done. injection Hin as <-.
      apply agrees_head in Hstack as (rest & -> & _). rewrite Forall_singleton in Hall.
      change (lift_value ObjectValue (enable_service allow (GlobalRead name) (resolve_global api name)) =
        lift_value ObjectValue (resolve_global api name)). by rewrite /enable_service Hall.
    - destruct known as [|[[name|]|] [|[[x|]|] known]]; try done. injection Hin as <-.
      apply agrees_head in Hstack as (ys & -> & Hys).
      apply agrees_head in Hys as (rest & -> & _). rewrite Forall_singleton in Hall.
      change (lift_value ObjectValue (enable_service allow (AttributeRead x name)
        (lookup_field api x name)) = lift_value ObjectValue (lookup_field api x name)).
      by rewrite /enable_service Hall.
    - destruct known as [|[[x|]|] known]; try done. injection Hin as <-.
      apply agrees_head in Hstack as (rest & -> & _). rewrite Forall_singleton in Hall.
      change (lift_value (λ n, ScalarValue (length_Z n)) (enable_service allow (LengthRead x)
        (raw_length api x)) = lift_value (λ n, ScalarValue (length_Z n)) (raw_length api x)).
      by rewrite /enable_service Hall.
    - destruct known as [|[[|z]|] known]; try done. injection Hin as <-.
      apply agrees_head in Hstack as (rest & -> & _). rewrite Forall_singleton in Hall.
      change (lift_value ObjectValue (enable_service allow (IntegerBuild z) (wrap_integer api z)) =
        lift_value ObjectValue (wrap_integer api z)). by rewrite /enable_service Hall.
  Qed.
End Pass.
