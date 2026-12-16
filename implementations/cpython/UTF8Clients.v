From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Text Representation StatefulDecode.
From SnakeEyes.Iris Require Import Ownership Contract.
From SnakeEyes.CAPI Require Import Forward CString Reference ObjectCall StatefulDecode.
From SnakeEyes.CPython Require Import UnicodeFromCode UnicodeCharCode UnicodeDecode
  UTF8Frame UTF8ASCII UTF8Count UTF8Cache UTF8Build UTF8Decode
  Increment ReferenceCounts ConstantCounts.
From SnakeEyes.Examples.Stateful Require Import Code.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Client.
  Context `{!refinedcG Σ}.

  Lemma wp_client_utf8_stateful client api p iv n errors out Φ :
    val_to_Z iv ssize_t = Some n ->
    fntbl_entry client (impl_client_utf8 api) -∗
    WP stateful_call api p iv errors out {{ Φ }} -∗
    WP stateful_call client p iv errors out {{ Φ }}.
  Proof.
    iIntros (Hi) "Hfn Hrun".
    iApply (wp_forward [("data", PtrOp); ("size", IntOp ssize_t); ("errors", PtrOp);
      ("consumed", PtrOp)] client api [val_of_loc p; iv; val_of_loc errors; val_of_loc out]
      with "Hfn Hrun"); [check_forwarder|check_arguments].
  Qed.

  Theorem wp_client_utf8_cached e client api core rt p iv errors out saved data u :
    val_to_Z iv i64 = Some (character_count data) -> utf8_hit rt data u ->
    fntbl_entry client (impl_client_utf8 api) -∗
    fntbl_entry api (impl_PyUnicode_DecodeUTF8Stateful core) -∗
    fntbl_entry core (utf8_body e) -∗ hit_entry e rt data -∗
    loc_in_bounds rt (ly_size UnicodeCharCode.struct_runtime) -∗
    byte_buffer p data -∗ count_slot out saved -∗
    WP stateful_call client p iv errors out {{ hit_result p data out saved u }}.
  Proof.
    iIntros (Hi Hhit) "Hclient Hapi Hcore Hget Hrt Hp Hslot".
    iApply (wp_client_utf8_stateful _ _ _ _ _ _ _ _ Hi with "Hclient").
    iApply (wp_PyUnicode_DecodeUTF8Stateful _ _ _ _ _ _ _ _ Hi with "Hapi").
    by iApply (wp_utf8_cached _ _ _ _ _ _ _ _ _ _ Hi Hhit with "Hcore Hget Hrt Hp Hslot").
  Qed.
End Client.

Section Decode.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable decoded : decoder_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Local Notation profile := (ascii_decoder decoded).

  Theorem run_client_utf8_ascii e client api core rt a saved req w :
    Forall ascii_range (input req) ->
    fntbl_entry client (impl_client_utf8 api) -∗
    fntbl_entry api (impl_PyUnicode_DecodeUTF8Stateful core) -∗
    fntbl_entry core (utf8_body e) -∗ utf8_ready profile runtime owned e rt a req w -∗
    supplied (Stateful U8) a saved req -∗ runtime w None -∗
    run (object_binding owned (call_decoder (Stateful U8) client)) a
      (utf8_decoded profile runtime a saved req w).
  Proof.
    iIntros (Hbytes) "Hclient Hapi Hcore Huse Ha Hw".
    iDestruct "Ha" as "[%Hlayout Ha]". have Hi := proj1 (proj2 Hlayout).
    iApply (wp_client_utf8_stateful _ _ _ _ _ _ _ _ Hi with "Hclient").
    iApply (run_stateful_ascii _ _ _ e api core rt _ _ _ _ (ascii_decoder_effects decoded)
      Hbytes with "Hapi Hcore Huse [Ha] Hw"). by iFrame.
  Qed.
End Decode.

Section Root.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id} {E : Type}.
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable rest : object_heap Id -> option E -> iProp Σ.
  Local Notation runtime := (counted_runtime γ ptr outside rest).

  Theorem wp_client_utf8_root e client api core rt p iv errors out saved data w x :
    val_to_Z iv i64 = Some (character_count data) -> live w x -> utf8_hit rt data (ptr x) ->
    fntbl_entry client (impl_client_utf8 api) -∗
    fntbl_entry api (impl_PyUnicode_DecodeUTF8Stateful core) -∗
    fntbl_entry core (utf8_body e) -∗ hit_entry e rt data -∗
    loc_in_bounds rt (ly_size UnicodeCharCode.struct_runtime) -∗
    byte_buffer p data -∗ count_slot out saved -∗
    low_count (ptr x) (max_int u32) -∗ runtime w None -∗
    WP stateful_call client p iv errors out {{ v,
      hit_result p data out saved (ptr x) v ∗
      low_count (ptr x) (max_int u32) ∗ root γ x ∗ runtime w None }}.
  Proof.
    iIntros (Hi Hlive Hhit) "Hclient Hapi Hcore Hget Hrt Hp Hslot Hsat Hw".
    iPoseProof (wp_client_utf8_cached _ _ _ _ _ _ _ _ _ _ _ _ Hi Hhit
      with "Hclient Hapi Hcore Hget Hrt Hp Hslot") as "Hrun".
    iApply wp_fupd. iApply (wp_wand with "Hrun"). iIntros (v) "$".
    iPoseProof (retain_live γ ptr outside rest w x None Hlive with "Hw") as "Hcount".
    by iMod (saturated_retain with "Hsat Hcount") as "[$ [[_ $] $]]".
  Qed.
End Root.
