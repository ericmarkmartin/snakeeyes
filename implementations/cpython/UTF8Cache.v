From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text Representation.
From SnakeEyes.CAPI Require Import CString StatefulDecode.
From SnakeEyes.CPython Require Import UnicodeFromCode UnicodeCharCode UnicodeDecode
  UnicodeEmpty CharAddress CharCache CachedText UTF8Frame UTF8Count UTF8Start UTF8Single.

Local Open Scope Z_scope.

(* Both projections of the pinned runtime have the same extent. *)
Lemma cache_extent :
  ly_size UnicodeFromCode.struct_runtime = ly_size UnicodeCharCode.struct_runtime.
Proof. reflexivity. Qed.

Inductive utf8_hit (rt : loc) : text -> loc -> Prop :=
| HitEmpty : utf8_hit rt [] (empty_unicode rt)
| HitOne b : ascii_range b -> utf8_hit rt [b] (char_cache rt b).

Lemma utf8_hit_cached rt data u :
  utf8_hit rt data u -> cached_text rt data u.
Proof. destruct 1 as [|b Hb]; constructor. unfold ascii_range in Hb. lia. Qed.

Section Cache.
  Context `{!refinedcG Σ}.

  Definition hit_entry e rt (data : text) :=
    match data with
    | [] => fntbl_entry (uw_empty e) (impl_unicode_get_empty rt)
    | _ => fntbl_entry (uw_char e) (impl_get_latin1_char rt)
    end.

  Definition hit_result p data out saved u v :=
    (⌜v = val_of_loc u⌝ ∗ byte_buffer p data ∗
      count_post out saved (full_count saved (character_count data)))%I.

  (* No read from the errors argument, no writer initialization and no
     call to the allocator on either cache path. *)
  Theorem wp_utf8_cached e api rt p iv errors out saved data u :
    val_to_Z iv i64 = Some (character_count data) -> utf8_hit rt data u ->
    fntbl_entry api (utf8_body e) -∗ hit_entry e rt data -∗
    loc_in_bounds rt (ly_size UnicodeCharCode.struct_runtime) -∗
    byte_buffer p data -∗ count_slot out saved -∗
    WP utf8_core api p iv errors out {{ hit_result p data out saved u }}.
  Proof.
    iIntros (Hi Hhit) "Hfn Hget Hrt Hp Hslot". destruct Hhit as [|b Hb].
    - iApply (wp_utf8_empty _ _ _ _ _ _ _ _ Hi with "Hfn Hslot"). iIntros "Hout".
      iEval (rewrite -cache_extent) in "Hrt".
      iPoseProof (wp_unicode_get_empty _ _ with "Hget Hrt") as "Hget".
      iApply (wp_wand with "Hget"). iIntros (v) "Hv". by iFrame.
    - iApply (wp_utf8_char _ _ _ _ _ _ _ b _ Hi (proj2 Hb) with "Hfn Hp Hslot").
      iIntros (v Hv) "Hp Hout".
      iPoseProof (wp_get_latin1_char _ _ _ _ Hv with "Hget Hrt") as "Hget".
      iApply (wp_wand with "Hget"). iIntros (r) "Hr". by iFrame.
  Qed.
End Cache.
