From SnakeEyes.Palladium Require Import Typing.

(* Discharge only structural facts by conversion. The user supplies
   the semantic rule at each call and proves the final refinements. *)
Ltac palladium_step :=
  first [ eapply TyCopy; [reflexivity|]
        | eapply TyIfZero; [reflexivity|intro|intro]
        | eapply TyReturnScalar; [reflexivity|]
        | eapply TyConstant ].

Ltac palladium_call rule :=
  eapply TyCall; [reflexivity| |eapply rule|]; first (lazy; reflexivity).
