From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Operators.
From SnakeEyes.CAPI Require Import Binary Operators.
From SnakeEyes.Examples.Operators Require Import Code.

Definition operator_client request :=
  match request with
  | Binary SnakeEyes.Runtime.Operators.Add Ordinary => impl_client_Add
  | Binary SnakeEyes.Runtime.Operators.Subtract Ordinary => impl_client_Subtract
  | Binary SnakeEyes.Runtime.Operators.Multiply Ordinary => impl_client_Multiply
  | Binary SnakeEyes.Runtime.Operators.MatrixMultiply Ordinary => impl_client_MatrixMultiply
  | Binary SnakeEyes.Runtime.Operators.FloorDivide Ordinary => impl_client_FloorDivide
  | Binary SnakeEyes.Runtime.Operators.TrueDivide Ordinary => impl_client_TrueDivide
  | Binary SnakeEyes.Runtime.Operators.Remainder Ordinary => impl_client_Remainder
  | Binary SnakeEyes.Runtime.Operators.Lshift Ordinary => impl_client_Lshift
  | Binary SnakeEyes.Runtime.Operators.Rshift Ordinary => impl_client_Rshift
  | Binary SnakeEyes.Runtime.Operators.BitAnd Ordinary => impl_client_And
  | Binary SnakeEyes.Runtime.Operators.BitXor Ordinary => impl_client_Xor
  | Binary SnakeEyes.Runtime.Operators.BitOr Ordinary => impl_client_Or
  | Binary SnakeEyes.Runtime.Operators.Add InPlace => impl_client_InPlaceAdd
  | Binary SnakeEyes.Runtime.Operators.Subtract InPlace => impl_client_InPlaceSubtract
  | Binary SnakeEyes.Runtime.Operators.Multiply InPlace => impl_client_InPlaceMultiply
  | Binary SnakeEyes.Runtime.Operators.MatrixMultiply InPlace => impl_client_InPlaceMatrixMultiply
  | Binary SnakeEyes.Runtime.Operators.FloorDivide InPlace => impl_client_InPlaceFloorDivide
  | Binary SnakeEyes.Runtime.Operators.TrueDivide InPlace => impl_client_InPlaceTrueDivide
  | Binary SnakeEyes.Runtime.Operators.Remainder InPlace => impl_client_InPlaceRemainder
  | Binary SnakeEyes.Runtime.Operators.Lshift InPlace => impl_client_InPlaceLshift
  | Binary SnakeEyes.Runtime.Operators.Rshift InPlace => impl_client_InPlaceRshift
  | Binary SnakeEyes.Runtime.Operators.BitAnd InPlace => impl_client_InPlaceAnd
  | Binary SnakeEyes.Runtime.Operators.BitXor InPlace => impl_client_InPlaceXor
  | Binary SnakeEyes.Runtime.Operators.BitOr InPlace => impl_client_InPlaceOr
  | Divmod => impl_client_Divmod
  end.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {World Object Slot Exception : Type}.
  Variable model : operator_model World Object Slot Exception.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver owned_ref : loc -> Object -> iProp Σ.

  Lemma wp_operator_client request client api p q x y w :
    fntbl_entry client (operator_client request api) -∗
    binary_spec model runtime receiver owned_ref request api -∗
    receiver p x -∗ receiver q y -∗ runtime w None -∗
    WP call_pair client p q {{ binary_post model runtime receiver owned_ref request p q x y w }}.
  Proof.
    iIntros "Hfn #Hapi Hp Hq Hw".
    have Hbody : operator_client request api = binary_forwarder api
      by destruct request as [[] []|].
    rewrite Hbody. iApply (wp_forward_pair with "Hfn"). iApply ("Hapi" with "Hp Hq Hw").
  Qed.
End Clients.

From SnakeEyes.CAPI Require Import Ternary.

Section Power.
  Context `{!refinedcG Σ}.
  Context {World Object Slot Exception : Type}.
  Variable model : power_model World Object Slot Exception.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver owned_ref : loc -> Object -> iProp Σ.

  Lemma wp_power_client how client api p q r x y z w :
    fntbl_entry client (match how with Ordinary => impl_client_power api
                                     | InPlace => impl_client_ipower api end) -∗
    power_spec model runtime receiver owned_ref how api -∗
    receiver p x -∗ receiver q y -∗ receiver r z -∗ runtime w None -∗
    WP call_three client p (val_of_loc q) r {{ power_post model runtime receiver owned_ref how p q r x y z w }}.
  Proof.
    iIntros "Hfn #Hapi Hp Hq Hr Hw".
    iPoseProof ("Hapi" with "Hp Hq Hr Hw") as "Hcall".
    destruct how; iApply (wp_forward_three client api PtrOp with "Hfn Hcall");
      (apply val_of_loc_n_length || apply mem_cast_id_loc).
  Qed.
End Power.
