From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Protocol.
From SnakeEyes.CAPI Require Import Unary.

Section Protocol.
  Context `{!refinedcG Σ}.
  Context {World Object Exception : Type}.
  Variable capabilities : World -> Object -> capability -> bool.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver : loc -> Object -> iProp Σ.

  Definition check_post check p o w err v : iProp Σ :=
    (⌜val_to_Z v i32 = Some (if supports check (capabilities w o) then 1 else 0)⌝ ∗
     receiver p o ∗ runtime w err)%I.

  Definition check_spec check (api : loc) : iProp Σ :=
    (□ ∀ p o w err, receiver p o -∗ runtime w err -∗
        WP call_ptr api p {{ check_post check p o w err }})%I.
End Protocol.
