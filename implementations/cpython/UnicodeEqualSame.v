From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text StoredText.
From SnakeEyes.CAPI Require Import Text.
From SnakeEyes.CPython Require Import ASCIIMask UnicodeClass UnicodeJoinSource UnicodeJoinText
  UnicodeEqualView UnicodeEqualBounds UnicodeEqualStart UnicodeEqualEntry UnicodeEqualClients.
Require SnakeEyes.Examples.Text.Code.

Local Open Scope Z_scope.

(* Comparing an ASCII sequence with those same bytes never reaches
   the scalar scanner. On a non-ASCII layout the answer depends on
   whether the cache has already been populated. *)
Definition ue_same_result c (saved : option text) : Z :=
  if class_ascii c then 1 else match saved with None => 0 | Some _ => 1 end.

Lemma ue_same x saved s :
  (∀ t, saved = Some t -> t = s) ->
  ue_quick x saved s s ∧ ue_result x saved s s = ue_same_result (ui_class x) saved.
Proof.
  intros Hsaved. split.
  - right. right. rewrite /ue_outside bool_decide_eq_true_2; [done|lia].
  - have Heq : same_text s s = 1.
    { rewrite /same_text. by match goal with |- (if ?d then _ else _) = _ => destruct d end. }
    rewrite ue_result_cases /ue_same_result Heq.
    destruct (class_ascii (ui_class x)); first done. destruct saved as [t|].
    + by rewrite (Hsaved t eq_refl).
    + rewrite /uncached_equal. destruct (Nat.leb_spec0 (length s) (length s)); [done|lia].
Qed.

Section Identical.
  Context `{!refinedcG Σ}.

  Theorem wp_client_equal_same client api e views data p x saved q β bs i :
    uj_text x (byte_val <$> bs) ->
    (∀ t, saved = Some t -> t = byte_val <$> bs) ->
    val_to_Z i i64 = Some (character_count (byte_val <$> bs)) ->
    fntbl_entry client (Code.impl_client_equal_size api) -∗ ue_models api e -∗
    ue_entries e views data x -∗ uj_source p x -∗ ue_cache p x saved -∗ q ↦{β} scan_bytes bs -∗
    WP sized_expr client (p,q,i) {{ v,
      ⌜val_to_Z v i32 = Some (ue_same_result (ui_class x) saved)⌝ ∗
      uj_source p x ∗ ue_cache p x saved ∗ q ↦{β} scan_bytes bs }}.
  Proof.
    iIntros (Hx Hsaved Hi) "Hclient Hmodels Hentries Hs Hcache Hstr".
    have [Hquick Hreturn] := ue_same x _ _ Hsaved.
    rewrite -Hreturn.
    by iApply (wp_client_equal_size_quick _ _ _ _ _ _ _ _ _ _ _ _ _ Hx Hi Hquick
      with "Hclient Hmodels Hentries Hs Hcache Hstr").
  Qed.
End Identical.
