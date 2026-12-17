From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CPython Require Import CharWrite UnicodeUnit UnicodeClass UnicodeNewFrame UnicodeNewStorage
  UnicodeSliceFrame UnicodeKindFrame UnicodeSliceBuilders UnicodeFromASCII UnicodeSpanStorage UnicodeASCIIApi
  UnicodeUnitFrame UnicodeUnitApi UnicodeUnitChecks.
Require SnakeEyes.CPython.UnicodeFromCode SnakeEyes.CPython.UnicodeCharCode.

Record us_symbols := USSymbols {
  us_character : character_env; us_char : loc; us_copy : loc; us_scan : unicode_width -> loc
}.

Definition us_ascii b :=
  let ch := us_character b in UKASymbols (ch_data ch) (ch_new ch) (ch_cached ch) (us_copy b).

Definition us_units b new width :=
  let ch := us_character b in UUSymbols (ch_data ch) (ch_new ch)
    (match width with ByteWidth => ch_cached ch | _ => us_char b end)
    (us_copy b) (us_scan b width) (nu_empty new).

Section Calls.
  Context `{!refinedcG Σ}.

  (* The four constructors share the allocator, data accessor, copy
     function, singleton cache and empty-string helper. *)
  Definition us_calls e u b links new rt :=
    let ch := us_character b in
    (fntbl_entry (ul_from_kind e) (uk_body u) ∗
     fntbl_entry (ul_from_ascii e) (uka_body (us_ascii b)) ∗
     (∀ c, fntbl_entry (uk_unit u c) (uu_body (us_units b new (class_width c)) (class_width c))) ∗
     (∀ width, fntbl_entry (us_scan b width) (us_scanner width)) ∗
     fntbl_entry (us_char b) (character_body ch) ∗
     fntbl_entry (ch_cached ch) (UnicodeCharCode.impl_get_latin1_char rt) ∗
     fntbl_entry (ch_kind ch) UnicodeCharCode.impl_snakeeyes_unicode_kind ∗
     fntbl_entry (nu_empty new) (UnicodeFromCode.impl_unicode_get_empty rt) ∗
     loc_in_bounds rt (ly_size UnicodeFromCode.struct_runtime) ∗
     (∀ c, uk_writes (us_copy b) (ch_data ch) links c))%I.

  Lemma us_ascii_entries token e u b links new h N rt tbl :
    us_calls e u b links new rt -∗
    new_services token new h (ch_new (us_character b)) N rt tbl -∗
    uka_entries (ul_from_ascii e) (us_ascii b) links new rt.
  Proof.
    iIntros "(_ & #Hfn & _ & _ & _ & #Hcache & _ & #Hempty & #Hrt & #Hwrite) ([#Hnew _] & _)".
    iPoseProof ("Hwrite" $! CompactASCII) as "#Hcopy".
    by iFrame "Hfn Hnew Hcache Hempty Hrt Hcopy".
  Qed.

  Lemma us_unit_entries e u b links new rt c :
    us_calls e u b links new rt -∗
    uu_entries (uk_unit u c) (us_units b new (class_width c)) (class_width c) (us_character b) links rt.
  Proof.
    iIntros "(_ & _ & #Hunit & _ & #Hchar & #Hcache & #Hkind & #Hempty & #Hrt & #Hwrite)".
    iSplit; first by iApply "Hunit". iSplit; first done.
    iSplit; first by destruct (class_width c).
    by iFrame "Hcache Hkind Hrt Hwrite".
  Qed.
End Calls.
