(* A completed API operation either produces a value or sets an exception. *)
Inductive api_result (Value Exception : Type) :=
| Returned (value : Value)
| Raised (error : Exception).

Arguments Returned {Value Exception} _.
Arguments Raised {Value Exception} _.

(* An API chooses its own C return type, success encoding and error return.
   Even when the two encodings overlap, the indicator distinguishes them. *)
Definition encode_result {Value Exception C : Type}
    (success : Value -> C) (error_return : C) (out : api_result Value Exception)
    : C * option Exception :=
  match out with
  | Returned value => (success value, None)
  | Raised error => (error_return, Some error)
  end.
