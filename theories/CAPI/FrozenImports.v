From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result ImportExecution FrozenImports.
From SnakeEyes.Iris Require Import Contract FrozenImports.
From SnakeEyes.CAPI Require Import Unary Status Reference Binding AsciiConversion ImportCache.

Section Frozen.
  Context `{!refinedcG Σ}.
  Context {W A O P E : Type}.
  Variable m : frozen_model W A O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.

  Definition object_api api :=
    object_spec m runtime receiver NULL_loc (int_binding bool_code (call_ptr api)).

  Definition bytes_api api :=
    bytes_spec m runtime name (int_binding bool_code (from_bytes api)).

  Definition loaded_post := load_post m runtime receiver owned pointer_value.

  Lemma wp_null api w :
    object_api api -∗ runtime w None -∗
    WP call_ptr api NULL_loc {{ v, ⌜val_to_Z v i32 = Some 0⌝ ∗ runtime w None }}.
  Proof.
    iIntros "Hapi Hw".
    iPoseProof (run_null m runtime receiver NULL_loc (int_binding bool_code (call_ptr api))
      w with "Hapi Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H". iDestruct "H" as (out Hv) "[-> $]". done.
  Qed.

  Lemma wp_start api get p key w :
    safe m (Some key) w ->
    object_api api -∗ get_api (registry (execution m)) runtime receiver owned get -∗
    receiver p key -∗ runtime w None -∗
    WP call_ptr api p {{ v, ∃ out : api_result bool E,
      ⌜val_to_Z v i32 = Some (encode_result bool_code (-1) out).1⌝ ∗
      match out with
      | Returned true => WP call_ptr get p {{ loaded_post p key w }}
      | _ => loaded_post p key w (val_of_loc NULL_loc)
      end }}.
  Proof.
    iIntros (Hsafe) "Hapi Hget Hp Hw".
    iPoseProof (run_load m runtime receiver owned NULL_loc pointer_value
      (int_binding bool_code (call_ptr api)) (projected_binding (call_ptr get) id)
      p key w Hsafe with "Hapi Hget Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H". iDestruct "H" as (out Hv) "H".
    iExists out. iSplit; first done. destruct out as [[]|e]; first done.
    all: iApply "H"; iPureIntro; apply val_to_of_loc.
  Qed.
End Frozen.
