From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs Representation Objects.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import CString Indexed Ternary Reference.
From SnakeEyes.CPython Require Import IdentityCode UnicodeFromCode UnicodeCharCode
  CharAddress CharWrite UnicodeChar UnicodeOrdinal OrdinalClients UnicodeDecode
  UTF8Frame UTF8Cache UTF8ASCII Increment ReferenceCounts ReleaseCounts CountedIdentity
  SaturatedRelease CachedTemporary.
From SnakeEyes.Examples.Text Require Import Code Proof ByteIdentity.

Local Open Scope Z_scope.

Section Character.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id} {E : Type}.
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable rest : object_heap Id -> option E -> iProp Σ.
  Local Notation runtime := (release_runtime γ ptr outside rest).
  Local Notation post := (cached_integer γ ptr outside rest).

  Lemma wp_same_ascii_ordinal o e helper ordinal drop same rt b w x :
    ascii_range (byte_val b) -> live w x -> ptr x = char_cache rt (byte_val b) ->
    fntbl_entry helper (impl_same_ordinal ordinal drop same) -∗
    fntbl_entry ordinal (ordinal_body o) -∗ fntbl_entry (ord_char o) (character_body e) -∗
    fntbl_entry (ch_cached e) (impl_get_latin1_char rt) -∗
    fntbl_entry same impl_Py_Is -∗ decref_entries drop -∗
    loc_in_bounds rt (ly_size UnicodeCharCode.struct_runtime) -∗
    low_count (ptr x) (max_int u32) -∗ runtime w None -∗
    WP ascii_compare helper b (ptr x) {{ post x w 1 }}.
  Proof.
    iIntros (Hb Hx Hptr) "Hhelper Hord Hchar Hget Hsame Hdrop Hrt Hsat Hw".
    have Hi := val_to_of_Z _ _ _ _ (promoted_octet b).
    have Hsmall : 0 ≤ byte_val b < 256 by unfold ascii_range in Hb; lia.
    iApply (wp_same_ordinal _ _ _ _ _ _ _ _ Hi with "Hhelper").
    iPoseProof (wp_ordinal_cached _ _ _ _ _ _ Hi Hsmall with "Hord Hchar Hget Hrt") as "Hget".
    iApply wp_fupd. iApply (wp_wand with "Hget"). iIntros (v ->). rewrite -Hptr.
    iApply (cached_steps γ ptr outside rest x w 1 _ _ Hx with "Hdrop Hsat Hw").
    iIntros "Hsat Hw". by iApply (wp_cached_same with "Hsame Hsat Hw").
  Qed.

  (* The same singleton is returned twice. Both roots are acquired and
     released independently. The model needs only that object's share
     and no Latin-1 table entries for the other bytes. *)
  Theorem wp_client_ascii_identity e o ch client decode stateful core helper ordinal
      drop same rt b w x :
    ascii_range (byte_val b) -> live w x -> ptr x = char_cache rt (byte_val b) ->
    uw_char e = ch_cached ch ->
    fntbl_entry client (impl_client_ascii_identity decode drop helper) -∗
    fntbl_entry helper (impl_same_ordinal ordinal drop same) -∗
    fntbl_entry decode (impl_PyUnicode_DecodeUTF8 stateful) -∗
    fntbl_entry stateful (impl_PyUnicode_DecodeUTF8Stateful core) -∗
    fntbl_entry core (utf8_body e) -∗
    fntbl_entry ordinal (ordinal_body o) -∗ fntbl_entry (ord_char o) (character_body ch) -∗
    fntbl_entry (ch_cached ch) (impl_get_latin1_char rt) -∗
    fntbl_entry same impl_Py_Is -∗ decref_entries drop -∗
    loc_in_bounds rt (ly_size UnicodeCharCode.struct_runtime) -∗
    low_count (ptr x) (max_int u32) -∗ runtime w None -∗
    WP Call (Val client) [Val [MByte b None]] {{ post x w 1 }}.
  Proof.
    iIntros (Hb Hx Hptr Hsame) "Hclient Hhelper Hdecode Hstate Hcore Hord Hchar
      #Hget Hsame #Hdrop #Hrt Hsat Hw".
    iApply (wp_ascii_identity with "Hclient"). iIntros (a) "Ha".
    have Hi : val_to_Z (i2v 1 i64) i64 = Some 1 by done.
    iApply (wp_PyUnicode_DecodeUTF8 _ _ _ _ _ _ _ Hi with "Hdecode").
    iApply (wp_PyUnicode_DecodeUTF8Stateful _ _ _ _ _ _ _ _ Hi with "Hstate").
    iPoseProof (wp_utf8_cached e core rt a (i2v 1 i64) NULL_loc NULL_loc None
      [byte_val b] (char_cache rt (byte_val b)) Hi (HitOne _ _ Hb)
      with "Hcore [] Hrt Ha []") as "Hrun".
    { rewrite /hit_entry Hsame. done. }
    { done. }
    iApply wp_fupd. iApply (wp_wand with "Hrun"). iIntros (v) "(-> & $ & _)".
    rewrite -Hptr.
    iApply (cached_steps γ ptr outside rest x w 1 _ _ Hx with "Hdrop Hsat Hw").
    iIntros "Hsat Hw".
    by iApply (wp_same_ascii_ordinal with "Hhelper Hord Hchar Hget Hsame Hdrop Hrt Hsat Hw").
  Qed.

  (* The ownership premise of the API proof follows from the root and
     current store, even if earlier calls changed the heap. *)
  Lemma counted_identity_loan :
    ⊢ identity_loan runtime (counted_owned γ ptr) live (λ _, ptr).
  Proof.
    iIntros "!>" (p x w) "[-> Hroot] Hw".
    iDestruct "Hw" as (roots) "(Hstore & Hcounts & Hrest)".
    iDestruct (root_live with "Hstore Hroot") as %Hx.
    iAssert (loc_in_bounds (ptr x) 0) as "#Hb".
    { iDestruct (counted_alive _ _ _ _ _ Hx with "Hcounts") as "[$ _]". }
    iDestruct (loc_in_bounds_ptr_in_range with "Hb") as %[Hmin _].
    rewrite /min_alloc_start in Hmin.
    iSplit.
    { iPureIntro. rewrite /borrowed val_to_of_loc. repeat split; [done|lia]. }
    iSplitR; first by iApply wp_if_precond_alloc.
    iSplitL "Hroot"; first by iFrame. iExists roots. by iFrame.
  Qed.

  (* Link the sharper CPython result back to the API trace for any
     model that identifies this cached byte as a successful creation. *)
  Lemma cached_comparison_post
      (model : codec_model (object_heap Id) Id E) finalize n x w v :
    ascii_range n -> build (Codecs.strings model) [n] w (Returned x) w ->
    post x w 1 v -∗ low_count (ptr x) (max_int u32) ∗
      comparison_post (ascii_codec model) runtime (released outside finalize) n w v.
  Proof.
    iIntros (Hn Hbuild) "(%Hv & $ & Hw)".
    iExists 1, None, w. iFrame. iPureIntro. split; first done.
    eapply (Compared _ _ _ _ x w x w 1 w w).
    - apply ascii_codec_call; [apply ascii_codec_effects|by constructor|done].
    - have Hrange : ((0 <=? n) && (n <=? 1114111))%bool = true.
      { unfold ascii_range in Hn. apply andb_true_iff. split; apply Z.leb_le; lia. }
      by rewrite /ordinal Hrange.
    - by left.
    - by left.
    - by left.
  Qed.
End Character.
