From Stdlib Require Import ZArith Lia.
From SnakeEyes.Runtime Require Import Result.
Local Open Scope Z_scope.

Inductive conversion := AsIndex | AsLong | AsFloat.
Inductive conversion_route := AlreadyExact | IntMethod | FloatMethod | IndexMethod | OtherInput.
Inductive number_feature := ExactInt | ExactFloat | HasInt | HasFloat | HasIndex.

Definition conversion_path op (has : number_feature -> bool) :=
  match op with
  | AsIndex => if has ExactInt then AlreadyExact else IndexMethod
  | AsLong =>
      if has ExactInt then AlreadyExact else if has HasInt then IntMethod
      else if has HasIndex then IndexMethod else OtherInput
  | AsFloat =>
      if has ExactFloat then AlreadyExact else if has HasFloat then FloatMethod
      else if has HasIndex then IndexMethod else OtherInput
  end.

Definition exact_feature op :=
  match op with AsIndex | AsLong => ExactInt | AsFloat => ExactFloat end.

Definition valid_base (radix : Z) := radix = 2 \/ radix = 8 \/ radix = 10 \/ radix = 16.

(* Index conversion can execute user code. The signed-size policy applies
   only to overflow of a successfully obtained integer. *)
Definition clip_index m n := Z.max (-(m + 1)) (Z.min m n).

Lemma clip_index_fits m n :
  0 <= m -> -(m + 1) <= clip_index m n <= m.
Proof. unfold clip_index. lia. Qed.

Record conversion_model (W O E : Type) := {
  feature : W -> O -> number_feature -> bool;
  convert : conversion -> conversion_route -> O -> W -> api_result O E -> W -> Prop;
  index_value : O -> W -> api_result Z E -> W -> Prop;
  invalid_base : Z -> W -> E -> W -> Prop;
  format_integer : Z -> Z -> W -> api_result O E -> W -> Prop;
  unicode_result : W -> O -> Prop;
  exception_class : W -> O -> Prop;
  overflow_error : O -> W -> E -> W -> Prop
}.
Arguments feature {W O E} _.
Arguments convert {W O E} _.
Arguments index_value {W O E} _.
Arguments invalid_base {W O E} _.
Arguments format_integer {W O E} _.
Arguments unicode_result {W O E} _.
Arguments exception_class {W O E} _.
Arguments overflow_error {W O E} _.

Section Conversion.
  Context {W O E : Type}.
  Variable model : conversion_model W O E.

  Definition convert_call op obj w out after :=
    match conversion_path op (feature model w obj) with
    | AlreadyExact => out = Returned obj /\ after = w
    | route => convert model op route obj w out after /\
        match out with
        | Returned value => feature model after value (exact_feature op) = true
        | Raised _ => True
        end
    end.

  Inductive base_call (obj : O) (radix : Z) (w : W) : api_result O E -> W -> Prop :=
  | BadBase e after : ~valid_base radix -> invalid_base model radix w e after ->
      base_call obj radix w (Raised e) after
  | BaseIndexError e after : valid_base radix -> index_value model obj w (Raised e) after ->
      base_call obj radix w (Raised e) after
  | Formatted n mid out after : valid_base radix -> index_value model obj w (Returned n) mid ->
      format_integer model radix n mid out after ->
      (match out with Returned value => unicode_result model after value | Raised _ => True end) ->
      base_call obj radix w out after.

  Inductive index_size (m : Z) (obj : O) (error : option O) (w : W) : api_result Z E -> W -> Prop :=
  | IndexError e after : index_value model obj w (Raised e) after ->
      index_size m obj error w (Raised e) after
  | IndexFits n after : index_value model obj w (Returned n) after ->
      -(m + 1) <= n <= m -> index_size m obj error w (Returned n) after
  | IndexClipped n after : error = None -> index_value model obj w (Returned n) after ->
      ~ (-(m + 1) <= n <= m) -> index_size m obj error w (Returned (clip_index m n)) after
  | IndexOverflow n mid cls e after : error = Some cls -> index_value model obj w (Returned n) mid ->
      ~ (-(m + 1) <= n <= m) -> overflow_error model cls mid e after ->
      index_size m obj error w (Raised e) after.

  Lemma clipped_error m obj w e after :
    index_size m obj None w (Raised e) after -> index_value model obj w (Raised e) after.
  Proof. intros H. inversion H; congruence. Qed.
End Conversion.
