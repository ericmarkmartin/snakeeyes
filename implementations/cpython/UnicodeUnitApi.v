From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CAPI Require Import Reference.
From SnakeEyes.CPython Require Import UnicodeUnit UnicodeClass CharWrite UnicodeEmpty
  CachedText UTF8Cache OrdinalApi UCS4Input FromWideClass UnicodeJoinText UnicodeKindFrame
  UnicodeSpanStorage UnicodeSpanReserve UnicodeSpanCache UnicodeASCIIApi
  UnicodeUnitPeak UnicodeUnitFrame UnicodeUnitSingle UnicodeFromUnits UnicodeUnitStorage.
Require SnakeEyes.CPython.UnicodeFromCode SnakeEyes.CPython.UnicodeCharCode.

Local Open Scope Z_scope.

Definition uu_one_body width e rt :=
  match width with
  | ByteWidth => UnicodeCharCode.impl_get_latin1_char rt
  | _ => character_body e
  end.

Section Constructors.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable model : text_model W O E.
  Variable inner : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Local Notation result := (uk_result model inner owned).

  Definition uu_entries api e width ch links rt :=
    (fntbl_entry api (uu_body e width) ∗
      fntbl_entry (uu_empty e) (UnicodeFromCode.impl_unicode_get_empty rt) ∗
      fntbl_entry (uu_single e) (uu_one_body width ch rt) ∗
      fntbl_entry (ch_cached ch) (UnicodeCharCode.impl_get_latin1_char rt) ∗
      fntbl_entry (ch_kind ch) UnicodeCharCode.impl_snakeeyes_unicode_kind ∗
      loc_in_bounds rt (ly_size UnicodeFromCode.struct_runtime) ∗
      (∀ c, uk_writes (uu_copy e) (uu_data e) links c))%I.

  Definition uu_services e ch new rt :=
    (text_cache model inner owned rt ∗ wide_character model inner owned ch ∗
      (∀ c, uk_credit token model inner owned (uu_new e) new c))%I.

  Definition uu_measurement e width d q s :=
    (⌜1 < character_count s⌝ -∗ d ↦{q} native_units width s -∗
      uu_scan (uu_max e) d q width s)%I.

  Lemma uu_one_character api e width ch links rt c w :
    codepoint c ->
    uu_entries api e width ch links rt -∗ text_cache model inner owned rt -∗
    wide_character model inner owned ch -∗ inner w None -∗
    uu_character e width c (result [c] w).
  Proof.
    intros Hc. iIntros "(_ & _ & Hone & Hcache & Hkind & Hrt & _) Htable Hwide Hw" (v Hv).
    iEval (rewrite cache_extent) in "Hrt".
    destruct width.
    1: by iApply (wp_uk_byte _ _ _ _ _ _ _ _ Hv with "Hone Hrt Htable Hw").
    all: iPoseProof (wp_character_built _ _ _ _ _ _ _ _ _ Hv Hc with
      "Hone Hcache Hkind Hrt Htable Hwide Hw") as "Hcall".
    all: iApply (wp_wand with "Hcall"); by iIntros (r) "$".
  Qed.

  Lemma uu_prepare api e width ch links new rt d q s w :
    uu_native width s ->
    uu_entries api e width ch links rt -∗ uu_services e ch new rt -∗
    uu_measurement e width d q s -∗ inner w None -∗ uu_work e width d q s (result s w).
  Proof.
    iIntros (Hvalid) "#Hentries (#Hcache & #Hwide & #Hcredit) Hmeasure Hw".
    iPoseProof "Hentries" as "(_ & #Hempty & _ & _ & _ & #Hrt & #Hwrite)".
    destruct s as [|c [|b s]].
    - iPoseProof (wp_unicode_get_empty with "Hempty Hrt") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (r ->).
      iApply (uk_cached with "Hcache Hw"). constructor.
    - iApply (uu_one_character with "Hentries Hcache Hwide Hw").
      by destruct Hvalid as [H _]; inversion H.
    - have Hn : 1 < character_count (c :: b :: s) by rewrite /character_count /=; lia.
      iSplitL "Hmeasure"; first by iApply "Hmeasure".
      iApply (uu_fresh token _ _ new links _ _ Hvalid with "Hwrite").
      iApply ("Hcredit" with "[] [] Hw"); last done.
      iPureIntro. exact (uu_class_fits _ (proj1 Hvalid)).
  Qed.

  (* This one-shot form retains the exact source address. It can
     carry an allocation bound specific to a Latin-1 subspan. *)
  Theorem wp_uu_selected api e width ch links new rt d q s w :
    uu_native width s -> has_layout_loc d (it_layout (unit_type width)) ->
    uu_entries api e width ch links rt -∗ uu_services e ch new rt -∗
    uu_measurement e width d q s -∗ d ↦{q} native_units width s -∗ inner w None -∗
    uk_call api d (character_count s) (λ v, d ↦{q} native_units width s ∗
      object_post inner owned (build model s w) v)%I.
  Proof.
    iIntros (Hvalid Hd) "#Hentries Hservices Hmeasure Hraw Hw".
    iPoseProof (uu_prepare _ _ _ _ _ _ _ _ _ _ _ Hvalid with
      "Hentries Hservices Hmeasure Hw") as "Hwork".
    iPoseProof "Hentries" as "[#Hfn _]".
    iPoseProof (wp__PyUnicode_FromUCS _ _ _ _ _ _ _ Hvalid Hd with "Hfn Hraw Hwork") as "Hcall".
    iIntros (v Hv). iApply wp_fupd. iApply (wp_wand with "(Hcall [])"); first done.
    iIntros (r) "[$ Hresult]". done.
  Qed.
End Constructors.
