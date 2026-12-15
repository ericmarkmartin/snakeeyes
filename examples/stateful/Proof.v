From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text StatefulDecode.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.CAPI Require Import Reference Forward StatefulDecode.
From SnakeEyes.Examples.Stateful Require Import Code.

Definition decoder_client sig :=
  match sig with
  | Stateful U7 => impl_client_utf7 | Stateful U8 => impl_client_utf8
  | Stateful U16 => impl_client_utf16 | Stateful U32 => impl_client_utf32
  | Final16 => impl_client_final16 | Final32 => impl_client_final32
  end.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : decoder_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned_ref : loc -> O -> iProp Σ.

  Lemma wp_client sig client api :
    fntbl_entry client (decoder_client sig api) -∗ decoder_spec model runtime owned_ref sig api -∗
    decoder_spec model runtime owned_ref sig client.
  Proof.
    iIntros "#Hfn #Hapi !>" (a saved req w) "Ha Hw".
    iDestruct "Ha" as "[%Hlayout Ha]". have Hsize := proj1 (proj2 Hlayout).
    iPoseProof ("Hapi" $! a saved req w with "[Ha] Hw") as "Hcall"; first by iFrame.
    destruct a as [p n err order written]. simpl in Hsize.
    destruct sig as [[]| |].
    1,2: iApply (wp_forward [("data", PtrOp); ("size", IntOp ssize_t); ("errors", PtrOp);
      ("consumed", PtrOp)] client api [val_of_loc p; n; val_of_loc err; val_of_loc written]
      with "Hfn Hcall"); [check_forwarder|check_arguments].
    1,2: iApply (wp_forward [("data", PtrOp); ("size", IntOp ssize_t); ("errors", PtrOp);
      ("order", PtrOp); ("consumed", PtrOp)] client api
      [val_of_loc p; n; val_of_loc err; val_of_loc order; val_of_loc written]
      with "Hfn Hcall"); [check_forwarder|check_arguments].
    all: iApply (wp_forward [("data", PtrOp); ("size", IntOp ssize_t); ("errors", PtrOp);
      ("order", PtrOp)] client api [val_of_loc p; n; val_of_loc err; val_of_loc order]
      with "Hfn Hcall"); [check_forwarder|check_arguments].
  Qed.

  (* A complete ASCII prefix followed by two bytes of a four-byte scalar.
     On success only the leading A was consumed. *)
  Corollary wp_utf8_prefix client api a saved w :
    let req := Request [65;240;159] None None true in
    fntbl_entry client (impl_client_utf8 api) -∗
    decoder_spec model runtime owned_ref (Stateful U8) api -∗
    supplied (Stateful U8) a saved req -∗ runtime w None -∗
    WP call_decoder (Stateful U8) client a {{ v, ∃ out written after,
      restored a saved req None written ∗ new_ref_result runtime owned_ref out after v ∗
      ⌜match out with
       | Returned obj => string_view (strings model) after obj [65] ∧ written = Some 1
       | Raised _ => written = None ∨ written = Some 1
       end⌝ }}.
  Proof.
    intros req. iIntros "Hfn Hapi Ha Hw".
    iPoseProof (wp_client (Stateful U8) with "Hfn Hapi") as "Hclient".
    iApply (wp_valid model runtime owned_ref (Stateful U8) client a saved req w [65] [240;159]
      with "Hclient Ha Hw"). reflexivity.
  Qed.

  (* The BOM changes the order slot before the isolated low surrogate
     fails. Under strict handling the original count slot is untouched. *)
  Corollary wp_utf16_invalid client api a saved w :
    let req := Request [254;255;220;0] None (Some Native) true in
    Runtime.StatefulDecode.strict model w U16 req ->
    fntbl_entry client (impl_client_utf16 api) -∗
    decoder_spec model runtime owned_ref (Stateful U16) api -∗
    supplied (Stateful U16) a saved req -∗ runtime w None -∗
    WP call_decoder (Stateful U16) client a {{ v, ⌜val_to_loc v = Some NULL_loc⌝ ∗
      restored a saved req (Some Big) None ∗ ∃ e after, runtime after (Some e) }}.
  Proof.
    intros req Hstrict. iIntros "Hfn Hapi Ha Hw".
    iPoseProof (wp_client (Stateful U16) with "Hfn Hapi") as "Hclient".
    iApply (wp_invalid model runtime owned_ref (Stateful U16) client a saved req w
      with "Hclient Ha Hw"); [done|reflexivity].
  Qed.
End Clients.
