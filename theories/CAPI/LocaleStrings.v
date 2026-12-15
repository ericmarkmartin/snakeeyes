From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text Memory SurrogateEscape LocaleStrings.
From SnakeEyes.Iris Require Import Contract LocaleStrings.
From SnakeEyes.CAPI Require Import Unary Binary CString Binding Memory.
Require SnakeEyes.CAPI.WideText.

Definition words data := WideText.units Runtime.WideText.Wide (Runtime.WideText.terminated data).

Section LocaleStrings.
  Context `{!refinedcG Σ}.
  Variable configured : configuration -> iProp Σ.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition source op (p : loc) data : iProp Σ :=
    match op with
    | ToWide => cstring p data
    | ToBytes => (⌜p.2 ≠ 0 ∧ has_layout_loc p (it_layout i32)⌝ ∗ p ↦ words data)%I
    end.

  Definition size (p : loc) (n : option Z) : iProp Σ :=
    match n with
    | None => (p ↦|it_layout size_t|)%I
    | Some i => (∃ v, ⌜has_layout_loc p (it_layout size_t) ∧ size_arg v i⌝ ∗ p ↦ v)%I
    end.

  (* The UTF-8 decoder reserves one word per input byte and an extra
     terminator. The unused tail can contain uninitialized bytes. *)
  Definition owned config op (input : text) (p : loc) data : iProp Σ :=
    match op with
    | ToWide => (∃ padding,
        ⌜p.2 ≠ 0 ∧ has_layout_loc p (it_layout i32) ∧
          (config = Utf8Mode ->
            length (words data ++ padding) = (4 * S (length input))%nat)⌝ ∗
        owned_block token RawDomain p (words data ++ padding))%I
    | ToBytes => (token MemDomain p (S (length data)) ∗ cstring p data)%I
    end.

  Definition entry (api : loc) : binding Σ (loc * option loc) loc :=
    pointer_result (λ a : loc * option loc, call_pair api a.1 (default NULL_loc a.2)).

  Definition locale_api op api :=
    convert_spec NULL_loc (max_int size_t) configured source size owned op (entry api).

  Lemma borrow_wide : ⊢ borrow_raw source owned (owned_block token) wp_if_precond.
  Proof.
    iIntros "!>" (bytes p wide) "H".
    iDestruct "H" as (padding [Hnz [Hal Hlength]]) "[Hticket Hbytes]".
    iDestruct (heap_mapsto_loc_in_bounds_0 with "Hbytes") as "#Hbounds".
    iSplitR; first by iApply wp_if_precond_alloc.
    rewrite heap_mapsto_app. iDestruct "Hbytes" as "[Hwords Htail]".
    iSplitL "Hwords"; first by iFrame. iIntros "[_ Hwords]".
    iExists (words wide ++ padding). rewrite /owned_block heap_mapsto_app. by iFrame.
  Qed.

  Definition copied data := copy_result NULL_loc owned data.

  Definition roundtrip_post p data v : iProp Σ :=
    (configured Utf8Mode ∗ cstring p data ∗
      ∃ r, ⌜val_to_loc v = Some r⌝ ∗ copied data r)%I.

  Definition start (encode raw : loc) p data v : iProp Σ :=
    (cstring p data ∗ ∃ q, ⌜val_to_loc v = Some q⌝ ∗ wp_if_precond q ∗
       ((⌜q = NULL_loc⌝ ∗ configured Utf8Mode) ∨
        (⌜q ≠ NULL_loc⌝ ∗ WP call_pair encode q NULL_loc {{ z, ∃ r,
          ⌜val_to_loc z = Some r⌝ ∗ WP call_ptr raw q {{ _, configured Utf8Mode ∗ copied data r }} }})))%I.

  Lemma wp_start decoder encoder raw p data :
    input_ok ToWide data ->
    locale_api ToWide decoder -∗ locale_api ToBytes encoder -∗ free_api token RawDomain raw -∗
    configured Utf8Mode -∗ cstring p data -∗
    WP call_pair decoder p NULL_loc {{ start encoder raw p data }}.
  Proof.
    iIntros (Hdata) "Hdecode Hencode Hraw Hready Hp".
    iPoseProof (run_roundtrip NULL_loc (max_int size_t) configured source size owned
      (owned_block token) wp_if_precond (entry decoder) (entry encoder)
      (projected_binding (call_ptr raw) (λ _, tt)) p data Hdata
      with "Hdecode Hencode Hraw [] Hready Hp") as "Hcall"; first iApply borrow_wide.
    iApply (wp_wand with "Hcall"). iIntros (v) "H". iDestruct "H" as (q Hv) "[$ H]".
    iExists q. iSplit; first done. iDestruct "H" as "[[-> Hready]|[%Hnz Htest]]".
    - iSplitR; first iApply wp_if_precond_null. iLeft. by iFrame.
    - iDestruct "Htest" as "[$ Hencode]". iRight. by iFrame.
  Qed.

  Lemma free_copy free data q :
    free_api token MemDomain free -∗ copied data q -∗
    wp_if_precond q ∗ (⌜q = NULL_loc⌝ ∨ (⌜q ≠ NULL_loc⌝ ∗ WP call_ptr free q {{ _, emp }})).
  Proof.
    iIntros "Hfree [->|[%Hnz [Htoken Hstring]]]".
    - iSplitR; first iApply wp_if_precond_null. by iLeft.
    - iDestruct "Hstring" as (bs [Hp [Hdata Hnul]]) "Hbytes".
      iDestruct (heap_mapsto_loc_in_bounds_0 with "Hbytes") as "#Hbounds".
      iSplitR; first by iApply wp_if_precond_alloc. iRight. iSplit; first done.
      iApply (wp_free_block _ _ _ _ ((λ b, MByte b None) <$> (bs ++ [byte0]))
        with "Hfree [Htoken Hbytes]"). rewrite /owned_block.
      iFrame "Hbytes". rewrite length_fmap length_app -Hdata length_fmap /= Nat.add_1_r. done.
  Qed.
End LocaleStrings.
