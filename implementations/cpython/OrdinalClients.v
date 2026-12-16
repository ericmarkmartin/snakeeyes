From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Text.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Unary Text.
From SnakeEyes.CPython Require Import UnicodeCharCode CharAddress CharWrite UnicodeChar
  UnicodeOrdinal CachedText OrdinalApi Increment ConstantCounts ReferenceCounts.
From SnakeEyes.Examples.Text Require Import Code.
Require SnakeEyes.Examples.Text.Proof.

Local Open Scope Z_scope.

Section Clients.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : text_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.

  Theorem wp_client_ordinal_api o e client api rt :
    fntbl_entry client (impl_client_ordinal api) -∗
    fntbl_entry api (ordinal_body o) -∗ fntbl_entry (ord_char o) (character_body e) -∗
    fntbl_entry (ch_cached e) (impl_get_latin1_char rt) -∗
    fntbl_entry (ch_kind e) impl_snakeeyes_unicode_kind -∗
    loc_in_bounds rt (ly_size UnicodeCharCode.struct_runtime) -∗
    text_cache model runtime owned rt -∗ wide_character model runtime owned e -∗
    value_error model runtime o -∗ ordinal_spec model runtime owned client.
  Proof.
    iIntros "Hclient Hapi Hchar Hget Hkind Hrt Hcache Hwide Herr".
    iApply (Examples.Text.Proof.wp_ordinal with "Hclient").
    by iApply (wp_ordinal_api with "Hapi Hchar Hget Hkind Hrt Hcache Hwide Herr").
  Qed.

  Lemma wp_ordinal_cached o e api rt v n :
    val_to_Z v i32 = Some n -> 0 ≤ n < 256 ->
    fntbl_entry api (ordinal_body o) -∗ fntbl_entry (ord_char o) (character_body e) -∗
    fntbl_entry (ch_cached e) (impl_get_latin1_char rt) -∗
    loc_in_bounds rt (ly_size UnicodeCharCode.struct_runtime) -∗
    WP Call (Val api) [Val v] {{ r, ⌜r = val_of_loc (char_cache rt n)⌝ }}.
  Proof.
    iIntros (Hv Hsmall) "Hapi Hchar Hget Hrt".
    iApply (wp_PyUnicode_FromOrdinal _ _ _ _ _ Hv with "Hapi").
    rewrite /ordinal_route decide_True; last lia. iIntros (x Hx).
    by iApply (wp_unicode_char_cached _ _ _ _ _ Hx (proj2 Hsmall) with "Hchar Hget Hrt").
  Qed.

  (* For a known cached argument the caller needs none of the allocator,
     data, kind or exception services. *)
  Lemma wp_client_ordinal_cached o e client api rt v n :
    val_to_Z v i32 = Some n -> 0 ≤ n < 256 ->
    fntbl_entry client (impl_client_ordinal api) -∗
    fntbl_entry api (ordinal_body o) -∗ fntbl_entry (ord_char o) (character_body e) -∗
    fntbl_entry (ch_cached e) (impl_get_latin1_char rt) -∗
    loc_in_bounds rt (ly_size UnicodeCharCode.struct_runtime) -∗
    WP Call (Val client) [Val v] {{ r, ⌜r = val_of_loc (char_cache rt n)⌝ }}.
  Proof.
    iIntros (Hv Hsmall) "Hclient Hapi Hchar Hget Hrt".
    iApply (wp_forward_scalar i32 _ _ _ n with "Hclient"); first done.
    by iApply (wp_ordinal_cached with "Hapi Hchar Hget Hrt").
  Qed.
End Clients.

Section Root.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id} {E : Type}.
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable rest : object_heap Id -> option E -> iProp Σ.
  Local Notation runtime := (counted_runtime γ ptr outside rest).

  Theorem wp_client_ordinal_root o e client api rt v n x w :
    val_to_Z v i32 = Some n -> 0 ≤ n < 256 ->
    live w x -> ptr x = char_cache rt n ->
    fntbl_entry client (impl_client_ordinal api) -∗
    fntbl_entry api (ordinal_body o) -∗ fntbl_entry (ord_char o) (character_body e) -∗
    fntbl_entry (ch_cached e) (impl_get_latin1_char rt) -∗
    loc_in_bounds rt (ly_size UnicodeCharCode.struct_runtime) -∗
    low_count (ptr x) (max_int u32) -∗ runtime w None -∗
    WP Call (Val client) [Val v] {{ r, ⌜r = val_of_loc (ptr x)⌝ ∗
      low_count (ptr x) (max_int u32) ∗ root γ x ∗ runtime w None }}.
  Proof.
    iIntros (Hv Hsmall Hlive Hx) "Hclient Hapi Hchar Hget Hrt Hsat Hw".
    iPoseProof (wp_client_ordinal_cached _ _ _ _ _ _ _ Hv Hsmall
      with "Hclient Hapi Hchar Hget Hrt") as "Hrun".
    iApply wp_fupd. iApply (wp_wand with "Hrun"). iIntros (r ->).
    iPoseProof (retain_live γ ptr outside rest w x None Hlive with "Hw") as "Hcount".
    iMod (saturated_retain with "Hsat Hcount") as "[$ [[_ $] $]]". by rewrite Hx.
  Qed.
End Root.
