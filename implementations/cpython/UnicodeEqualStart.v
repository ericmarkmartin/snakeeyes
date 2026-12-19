From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text StoredText.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell ASCIIMask MemCompare Payload
  UnicodeClass UnicodeStored UnicodeFlags UnicodeData UnicodeJoinSource UnicodeJoinText
  UnicodeJoinProbe UnicodeSourceAccess UnicodeEqualFrame UnicodeEqualView UnicodeEqualFast
  UnicodeEqualCache UnicodeEqualGuard.
Require SnakeEyes.CPython.ContainerCode SnakeEyes.CPython.UnicodeDataCode SnakeEyes.CPython.UnicodeCharCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition ue_result x saved s bytes :=
  stored_utf8 (class_storage (ui_class x)) saved s bytes.

Lemma ue_result_cases x saved s bytes :
  ue_result x saved s bytes =
    if class_ascii (ui_class x) then same_text s bytes
    else match saved with Some t => same_text t bytes | None => uncached_equal s bytes end.
Proof. rewrite /ue_result. by destruct (ui_class x), saved. Qed.

Lemma ue_result_word x saved s bytes :
  val_to_Z (i2v (ue_result x saved s bytes) i32) i32 = Some (ue_result x saved s bytes).
Proof.
  rewrite ue_result_cases. destruct (class_ascii (ui_class x)); last destruct saved.
  all: rewrite /uncached_equal /equal_utf8 /same_text;
    repeat match goal with |- context [if ?d then _ else _] => destruct d end; done.
Qed.

(* Non-ASCII paths observe the payload through PyUnicode_READ.
   The direct ASCII memcmp path needs the exact source bytes. *)
Definition ue_layout_matches x s :=
  ui_count x = length s ∧ (class_ascii (ui_class x) = true -> uj_text x s).

Lemma ue_layout_text x s : uj_text x s -> ue_layout_matches x s.
Proof. by intros H; split; [exact (proj1 H)|]. Qed.

Section Start.
  Context `{!refinedcG Σ}.
  Implicit Types (f : var_name -> loc) (Φ : val -> iProp Σ).

  Definition ue_entries e views data x :=
    (fntbl_entry (ue_ascii e) UnicodeDataCode.impl_snakeeyes_unicode_ascii ∗
      fntbl_entry (ue_length e) ContainerCode.impl_PyUnicode_GET_LENGTH ∗
      fntbl_entry (ue_kind e) UnicodeCharCode.impl_snakeeyes_unicode_kind ∗
      data_entries (ue_data e) data (ui_path x) ∗ ue_views e views)%I.

  Definition ue_services e p x s (saved : option text) q β bs : iProp Σ :=
    if class_ascii (ui_class x) then mem_compare (ue_memcmp e)
    else match saved with
         | Some _ => mem_compare (ue_memcmp e)
         | None => ue_scalar e p x s q β bs
         end.

  Lemma ue_test_ascii api p x :
    fntbl_entry api UnicodeDataCode.impl_snakeeyes_unicode_ascii -∗
    uj_value (uj_source p x) (call_ptr api p) u32 (bool_to_Z (class_ascii (ui_class x))).
  Proof.
    iIntros "#Hentry !>" (Φ) "(%Hshape & Hlen & Hstate & Hrest) Hnext".
    iPoseProof (wp_snakeeyes_unicode_ascii with "Hentry Hstate") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[%Hv Hstate]".
    iApply ("Hnext" with "[] [Hlen Hstate Hrest]"); first by rewrite -(proj1 Hshape).
    by iFrame.
  Qed.

  Lemma wps_ue_start_layout e views data a b c f p x s (saved : option text) q β bs Φ :
    ue_layout_matches x s ->
    ue_entries e views data x -∗ ue_services e p x s saved q β bs -∗
    pointer_word a p -∗ pointer_word b q -∗ ue_measure c bs -∗ ue_stack f -∗
    uj_source p x -∗ ue_cache p x saved -∗ q ↦{β} scan_bytes bs -∗
    (pointer_word a p -∗ pointer_word b q -∗ ue_measure c bs -∗ ue_stack f -∗
      uj_source p x -∗ ue_cache p x saved -∗ q ↦{β} scan_bytes bs -∗
      Φ (i2v (ue_result x saved s (byte_val <$> bs)) i32)) -∗
    WPs Goto "#0" {{ ue_blocks e a b c f, Φ }}.
  Proof.
    iIntros (Hx) "(Hascii & Hlength & Hkind & Hdata & Hviews) Hservices".
    iIntros "Ha Hb Hc Hstack Hs Hcache Hstr Hnext".
    iPoseProof (ue_test_ascii _ p x with "Hascii") as "#Hflag".
    iPoseProof (read_uj_value _ _ a with "Hflag") as "#Htest".
    iPoseProof (uj_source_length _ p x with "Hlength") as "#Hlen".
    have Hcount : ui_length x = character_count s by rewrite /ui_length (proj1 Hx).
    iEval (rewrite Hcount) in "Hlen".
    ue_go. wps_bind. iApply ("Htest" with "[$Ha $Hs]"). iIntros (v Hv) "[Ha Hs]".
    rewrite ue_result_cases /ue_services. destruct (class_ascii (ui_class x)) eqn:Hflag.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iPoseProof (unicode_access_source _ _ _ p x with "Hkind Hdata") as "[_ #Hget]".
      iApply (wps_ue_ascii _ _ _ _ _ _ _ _ _ _ _ _ Hflag ((proj2 Hx) Hflag) with
        "Hget Hlen Hservices Ha Hb Hc Hstack Hs Hstr").
      iIntros "Ha Hb Hc Hstack Hs Hstr".
      by iApply ("Hnext" with "Ha Hb Hc Hstack Hs Hcache Hstr").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. ue_go. destruct saved.
      + by iApply (wps_ue_hit _ _ _ _ _ _ _ _ _ _ _ _ _ Hflag with
          "Hviews Hservices Ha Hb Hc Hstack Hs Hcache Hstr Hnext").
      + iApply (wps_ue_miss _ _ _ _ _ _ _ _ _ Hflag with "Hviews Ha Hs Hcache").
        iIntros "Ha Hs Hcache".
        iApply (wps_ue_guard with "Hlen Hservices Ha Hb Hc Hstack Hs Hstr").
        iIntros "Ha Hb Hc Hstack Hs Hstr".
        by iApply ("Hnext" with "Ha Hb Hc Hstack Hs Hcache Hstr").
  Qed.

  Lemma wps_ue_start e views data a b c f p x s (saved : option text) q β bs Φ :
    uj_text x s ->
    ue_entries e views data x -∗ ue_services e p x s saved q β bs -∗
    pointer_word a p -∗ pointer_word b q -∗ ue_measure c bs -∗ ue_stack f -∗
    uj_source p x -∗ ue_cache p x saved -∗ q ↦{β} scan_bytes bs -∗
    (pointer_word a p -∗ pointer_word b q -∗ ue_measure c bs -∗ ue_stack f -∗
      uj_source p x -∗ ue_cache p x saved -∗ q ↦{β} scan_bytes bs -∗
      Φ (i2v (ue_result x saved s (byte_val <$> bs)) i32)) -∗
    WPs Goto "#0" {{ ue_blocks e a b c f, Φ }}.
  Proof.
    intros Hx. apply wps_ue_start_layout. by apply ue_layout_text.
  Qed.
End Start.
