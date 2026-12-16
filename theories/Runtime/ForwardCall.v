From Stdlib Require Import ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import Result Effects Methods VectorArguments VectorCall VectorForward.

Section Forward.
  Context {W Key Slot E : Type} `{Countable Id}.
  Variable v : vector_model W Id Key Slot E.
  Variable call : Id -> vector_args Id -> effect W Id E.

  (* The selected callable is released even if preparing its actual
     argument vector fails. In particular the implementation of [call]
     may need the exact number of arguments after receiver selection. *)
  Definition pass_target x a found :=
    cleanup (drop_target (methods v)) (selected_target x found)
      (call found.1 (forwarded_args x a found)).

  Definition with_lookup name a : effect W Id E :=
    match vector_positional a with
    | [] => λ _ _ _, False
    | x :: xs => chain (lookup_method v x name)
        (pass_target x (VectorArgs xs (vector_keywords a)))
    end.
End Forward.

Section Direct.
  Context {W Key Slot E : Type} `{Countable Id}.
  Variable v : vector_model W Id Key Slot E.

  Lemma pass_direct x a found :
    pass_target v (direct v) x a found = forward v x a found.
  Proof. done. Qed.

  Lemma with_lookup_direct name a :
    with_lookup v (direct v) name a = perform v MethodEntry name a.
  Proof. done. Qed.
End Direct.
