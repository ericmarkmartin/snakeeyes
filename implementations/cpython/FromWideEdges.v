From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import Indexed Forward WideText.
From SnakeEyes.CPython Require Import WcslenModel WideCharNul UCS4Widen
  UnicodeCharCode CharAddress CharCache FromWideWord FromWideScanFrame FromWideScanBranch
  FromWideEntry FromWideShortcut.
From SnakeEyes.Examples.WideText Require Import Code.

Local Open Scope Z_scope.

Section Edges.
  Context `{!refinedcG Σ}.

  Definition fw_reader e r client api :=
    (fntbl_entry client (impl_client_from_wide api) ∗ fntbl_entry api (fw_export e r) ∗
      fntbl_entry (fw_max e) (fw_scanner e r) ∗ fntbl_entry (fw_size e) wcslen_body)%I.

  (* The Latin-1 fast path returns the exact cached pointer, including
     the NUL character when an explicit size of one is supplied. *)
  Theorem wp_client_from_byte e client api rt p v c :
    val_to_Z v i64 = Some 1 -> 0 ≤ c < 256 ->
    fw_reader e WideCast client api -∗
    fntbl_entry (fw_latin e) (impl_get_latin1_char rt) -∗
    loc_in_bounds rt (ly_size struct_runtime) -∗ source p 1 (Some [c]) -∗
    WP call_index client p v {{ r, source p 1 (Some [c]) ∗ ⌜r = val_of_loc (char_cache rt c)⌝ }}.
  Proof.
    iIntros (Hv Hsmall) "(Hclient & Hapi & Hscan & Hstrlen) Hget Hrt Hsrc".
    have Hu : c ∈ u8 by change (0 ≤ c ≤ 255); lia.
    have Hr : readable WideCast c.
    { split; last by simpl; lia. change (-2^31 ≤ c ≤ 2^31-1). lia. }
    have Hhit : fw_hit c [] = true.
    { rewrite /fw_hit (as_word_identity c ltac:(unfold codepoint; lia)).
      rewrite andb_true_iff !bool_decide_eq_true. split; [done|lia]. }
    iPoseProof (wcslen_model with "Hstrlen") as "Hsize".
    iApply (wp_forward_int i64 _ _ _ _ 1 with "Hclient"); first done.
    iApply (wp_from_entry _ _ _ _ _ _ (Some [c]) _ Hv ltac:(by left) ltac:(by constructor)
      with "Hapi Hscan Hsize Hsrc").
    rewrite /fw_input /fw_request Hhit.
    by iApply (wp_get_latin1_char _ _ _ _ (val_to_of_Z _ _ _ _ (unit_encoded _ _ Hu))
      with "Hget Hrt").
  Qed.

  (* The scanner reports the first invalid signed word and never
     allocates an output. The one-shot diagnostic receives its unsigned
     representation and restores the client's chosen resource. *)
  Theorem wp_client_from_invalid e r client api p v n s bad (P : iProp Σ) :
    val_to_Z v i64 = Some n -> input_ok (Some s) n -> Forall (readable r) s ->
    wide_first_bad s = Some bad ->
    fw_reader e r client api -∗ source p n (Some s) -∗ fw_range e bad P -∗
    WP call_index client p v {{ x, source p n (Some s) ∗ ⌜x = val_of_loc NULL_loc⌝ ∗ P }}.
  Proof.
    iIntros (Hv Hok Hfit Hbad) "(Hclient & Hapi & Hscan & Hstrlen) Hsrc Hrange".
    iPoseProof (wcslen_model with "Hstrlen") as "Hsize".
    iApply (wp_forward_int i64 _ _ _ _ n with "Hclient"); first done.
    iApply (wp_from_entry _ _ _ _ _ _ (Some s) _ Hv Hok Hfit with "Hapi Hscan Hsize Hsrc").
    destruct s as [|c rest]; first discriminate.
    rewrite /fw_input /fw_request Hbad. destruct (fw_hit c rest) eqn:Hhit.
    - inversion Hfit as [|? ? [Hc _] _]; subst.
      destruct (fw_hit_ok _ _ Hc Hhit) as [-> [_ Hvalid]].
      have Hnone : wide_first_bad [c] = None by apply wide_no_bad; constructor.
      congruence.
    - iDestruct "Hrange" as (cls) "[Hsym Hreport]". iExists cls. iFrame "Hsym".
      iIntros "Hsym" (ch Hch). iApply (wp_wand with "(Hreport Hsym [//])"). by iIntros (x) "$".
  Qed.
End Edges.

Example fw_reject_first : wide_first_bad [65; 1114111; -1; 1114112] = Some (-1).
Proof. done. Qed.
