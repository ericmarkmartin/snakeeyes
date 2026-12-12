From Stdlib Require Import ZArith Lia.
From SnakeEyes.Runtime Require Import Result.
Local Open Scope Z_scope.

Inductive integer_policy := CheckedSigned | CheckedUnsigned | MaskUnsigned.
Inductive integer_error := ExpectedInt | OutsideRange.
Inductive constructor := MakeInt | MakeBool.

Record integral_model (W O E : Type) := {
  integer_payload : W -> O -> option Z;
  invoke_index : O -> W -> api_result Z E -> W -> Prop;
  raise_integer : integer_error -> W -> E -> W -> Prop;
  build_int : Z -> W -> api_result O E -> W -> Prop;
  exact_integer : W -> O -> Prop;
  boolean : bool -> O
}.
Arguments integer_payload {W O E} _.
Arguments invoke_index {W O E} _.
Arguments raise_integer {W O E} _.
Arguments build_int {W O E} _.
Arguments exact_integer {W O E} _.
Arguments boolean {W O E} _.

Definition bounds (policy : integer_policy) (maximum n : Z) :=
  (match policy with CheckedSigned => -(maximum + 1) | _ => 0 end) <= n <= maximum.

(* AndOverflow reports the direction separately without raising. *)
Definition report_overflow (maximum n : Z) : Z * Z :=
  if n <? -(maximum + 1) then (-1, -1) else
  if maximum <? n then (-1, 1) else (n, 0).

Lemma report_fits maximum n :
  bounds CheckedSigned maximum n <-> report_overflow maximum n = (n, 0).
Proof.
  unfold bounds, report_overflow. destruct (Z.ltb_spec n (-(maximum+1))),
    (Z.ltb_spec maximum n); split; intros; try discriminate; try lia; auto.
Qed.

Section Integral.
  Context {W O E : Type}.
  Variable model : integral_model W O E.

  (* Plain unsigned conversions require a real integer. Signed and mask
     conversions use the index protocol only for non-integers. *)
  Definition extract policy obj w (out : api_result Z E) after :=
    match integer_payload model w obj with
    | Some n => out = Returned n /\ after = w
    | None =>
        match policy with
        | CheckedUnsigned => exists e, out = Raised e /\ raise_integer model ExpectedInt w e after
        | _ => invoke_index model obj w out after
        end
    end.

  Inductive narrow (policy : integer_policy) (maximum : Z) (obj : O) (w : W)
      : api_result Z E -> W -> Prop :=
  | ExtractionError e after : extract policy obj w (Raised e) after ->
      narrow policy maximum obj w (Raised e) after
  | Masked n after : policy = MaskUnsigned -> extract policy obj w (Returned n) after ->
      narrow policy maximum obj w (Returned (n mod (maximum + 1))) after
  | Fits n after : policy <> MaskUnsigned -> extract policy obj w (Returned n) after ->
      bounds policy maximum n -> narrow policy maximum obj w (Returned n) after
  | Overflow n mid e after : policy <> MaskUnsigned -> extract policy obj w (Returned n) mid ->
      ~ bounds policy maximum n -> raise_integer model OutsideRange mid e after ->
      narrow policy maximum obj w (Raised e) after.

  Lemma mask_known maximum obj w n out after :
    integer_payload model w obj = Some n ->
    narrow MaskUnsigned maximum obj w out after ->
    out = Returned (n mod (maximum + 1)) /\ after = w.
  Proof.
    intros Hpayload H. inversion H; subst; try contradiction.
    all: unfold extract in *; rewrite Hpayload in *; intuition congruence.
  Qed.

  Definition construct kind n w out after :=
    match kind with
    | MakeInt => build_int model n w out after /\
        match out with
        | Returned obj => exact_integer model after obj /\ integer_payload model after obj = Some n
        | Raised _ => True
        end
    | MakeBool => out = Returned (boolean model (negb (n =? 0))) /\ after = w
    end.
End Integral.
