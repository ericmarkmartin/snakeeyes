From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result.

(* A completed operation returns its encoded value with a clear indicator
   or -1 with the same exception and post-callback world. *)
Definition int_result {Σ World Value Exception}
    (runtime : World -> option Exception -> iProp Σ) (encode : Value -> Z)
    (out : api_result Value Exception) (after : World) (v : val) : iProp Σ :=
  let '(r, err) := encode_result encode (-1) out in
  (⌜val_to_Z v i32 = Some r⌝ ∗ runtime after err)%I.

Definition status_code (_ : unit) : Z := 0.
Definition bool_code (b : bool) : Z := if b then 1 else 0.

Definition status_post {Σ World Exception}
    (runtime : World -> option Exception -> iProp Σ)
    (action : api_result unit Exception -> World -> Prop) v : iProp Σ :=
  (∃ out after, ⌜action out after⌝ ∗ int_result runtime status_code out after v)%I.
