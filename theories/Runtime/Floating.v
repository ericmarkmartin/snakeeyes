From Stdlib Require Import ZArith.
From SnakeEyes.Runtime Require Import Result.

(* D denotes an opaque C double. Equality here identifies a carried value,
   without assuming the behavior of a C floating-point comparison. *)
Inductive extraction := FloatValue | LongValue | RealPart | ImagPart.
Inductive limit := MinNormal | MaxFinite.
Inductive construction (D : Type) :=
| BoxFloat (d : D) | TruncateLong (d : D) | BoxComplex (real imag : D).
Arguments BoxFloat {D} _.
Arguments TruncateLong {D} _.
Arguments BoxComplex {D} _ _.

Record floating_model (W O E D : Type) := {
  minus_one : D;
  positive_zero : D;
  bound : limit -> D;
  float_payload : W -> O -> option D;
  complex_payload : W -> O -> option (D * D);
  integer_payload : W -> O -> option Z;
  truncate : D -> option Z;
  convert_float : O -> W -> api_result D E -> W -> Prop;
  convert_long : option Z -> W -> api_result D E -> W -> Prop;
  (* None means that special method lookup found no __complex__. *)
  try_complex : O -> W -> api_result (option (D * D)) E -> W -> Prop;
  construct : construction D -> W -> api_result O E -> W -> Prop;
  parse : O -> W -> api_result O E -> W -> Prop;
  get_info : W -> api_result O E -> W -> Prop;
  info_fields : W -> O -> D -> D -> Prop
}.
Arguments minus_one {W O E D} _.
Arguments positive_zero {W O E D} _.
Arguments bound {W O E D} _.
Arguments float_payload {W O E D} _.
Arguments complex_payload {W O E D} _.
Arguments integer_payload {W O E D} _.
Arguments truncate {W O E D} _.
Arguments convert_float {W O E D} _.
Arguments convert_long {W O E D} _.
Arguments try_complex {W O E D} _.
Arguments construct {W O E D} _.
Arguments parse {W O E D} _.
Arguments get_info {W O E D} _.
Arguments info_fields {W O E D} _.

Section Floating.
  Context {W O E D : Type}.
  Variable model : floating_model W O E D.

  Definition as_double x w out after :=
    match float_payload model w x with
    | Some d => out = Returned d /\ after = w
    | None => convert_float model x w out after
    end.

  (* Both components validate a non-complex input via PyFloat_AsDouble
     when __complex__ is absent. The imaginary part is zero on success. *)
  Definition component (imag : bool) (parts : D * D) := if imag then snd parts else fst parts.
  Inductive convert_component (imag : bool) (x : O) (w : W) : api_result D E -> W -> Prop :=
  | Special parts after : try_complex model x w (Returned (Some parts)) after ->
      convert_component imag x w (Returned (component imag parts)) after
  | SpecialError e after : try_complex model x w (Raised e) after ->
      convert_component imag x w (Raised e) after
  | Fallback mid value after : try_complex model x w (Returned None) mid ->
      as_double x mid (Returned value) after ->
      convert_component imag x w (Returned (if imag then positive_zero model else value)) after
  | FallbackError mid e after : try_complex model x w (Returned None) mid ->
      as_double x mid (Raised e) after -> convert_component imag x w (Raised e) after.

  Definition extract op x w out after :=
    match op with
    | FloatValue => as_double x w out after
    | LongValue => convert_long model (integer_payload model w x) w out after /\
        match out with Returned _ => integer_payload model w x <> None | _ => True end
    | RealPart | ImagPart =>
        let imag := match op with ImagPart => true | _ => false end in
        match complex_payload model w x with
        | Some parts => out = Returned (component imag parts) /\ after = w
        | None => convert_component imag x w out after
        end
    end.

  Definition build request w out after :=
    construct model request w out after /\
    match out with
    | Raised _ => True
    | Returned x =>
        match request with
        | BoxFloat d => float_payload model after x = Some d
        | BoxComplex r i => complex_payload model after x = Some (r, i)
        | TruncateLong d => exists n, truncate model d = Some n /\ integer_payload model after x = Some n
        end
    end.

  Definition parse_call x w out after :=
    parse model x w out after /\
    match out with Returned y => exists d, float_payload model after y = Some d | _ => True end.

  Definition info_call w out after :=
    get_info model w out after /\
    match out with
    | Returned y => info_fields model after y (bound model MinNormal) (bound model MaxFinite)
    | _ => True
    end.
End Floating.
