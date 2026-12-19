From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Binary Text.
From SnakeEyes.CPython Require Import Fields SizeDispatch SequenceCheck TruthDispatch
  UCS4Input UnicodeUnit UnicodeClass UnicodeData UnicodeTypeLoan UnicodeJoinSource UnicodeJoinText
  UnicodeSliceLoan UnicodeTailSources UnicodeComparePlan UnicodeCompareRows UnicodeCompareLifetime
  UnicodeCompareStorage UnicodeCompareApi UnicodeCompareClients
  MemCompareModel MemCompareEntry WideCompareModel.
Require SnakeEyes.Examples.Text.Code.

Local Open Scope Z_scope.

Section Model.
  Context `{!refinedcG Σ}.

  Definition uo_models e :=
    (fntbl_entry (uo_bytes e) memcmp_body ∗ fntbl_entry (uo_wide e) wmemcmp_body)%I.

  Lemma uo_modeled e : uo_models e -∗ uo_libraries e.
  Proof.
    iIntros "[Hbytes Hwide]". iSplitL "Hbytes".
    - by iApply wp_memcmp.
    - by iApply wp_wmemcmp.
  Qed.

  (* Only the empty indirect left input to a scalar loop needs the
     terminator fraction. It witnesses allocation liveness without a
     read of the terminator's value. *)
  Definition uo_terminator x y (s : text) : iProp Σ :=
    match ui_path x, uo_path x y, s with
    | IndirectData d, UOLoop _, [] => ∃ α, d ↦{α} native_units (uo_width_of x) [0]
    | _, _, _ => emp
    end%I.

  Lemma uo_anchor_end x y s (R : iProp Σ) :
    ⊢ uo_anchor x y s (R ∗ uo_terminator x y s).
  Proof.
    rewrite /uo_anchor /uo_terminator. destruct (ui_path x), (uo_path x y); try done.
    iIntros (->) "[_ (%α & Hlast)]". iApply (heap_mapsto_alive with "Hlast").
    by destruct (uo_width_of x).
  Qed.

  Lemma uo_type_frame p (R T : iProp Σ) :
    unicode_type_loan p R -∗ unicode_type_loan p (R ∗ T).
  Proof.
    iIntros "(%t & %flags & %Hflag & #Hloan)". iExists t, flags. iSplit; first done.
    iIntros "!> [HR HT]". iDestruct ("Hloan" with "HR") as "($ & $ & Hback)".
    iIntros "Hp Hflags". iFrame "HT". by iApply ("Hback" with "Hp Hflags").
  Qed.

  (* Two concrete rows sharing one type record, with both memory
     comparators linked to their explicit Caesium implementations. *)
  Theorem wp_client_compare_rows client api f e links (p q : loc) x y s t cls flags :
    (p.2 = q.2 -> s = t) -> feature flags (1 ≪ 28) = true ->
    uj_text x s -> uj_text y t ->
    ul_aligned (ui_payload p x) (ui_class x) -> ul_aligned (ui_payload q y) (ui_class y) ->
    fntbl_entry client (Code.impl_client_compare api) -∗ uo_program api f e -∗ uo_models e -∗
    uo_entries e links x -∗ uo_entries e links y -∗
    object_type p cls -∗ object_type q cls -∗ type_flags cls flags -∗
    uj_source p x -∗ uj_source q y -∗ uo_terminator x y s -∗
    WP call_pair client p q {{ v, ⌜val_to_Z v i32 = Some (compare_text s t)⌝ ∗
      object_type p cls ∗ object_type q cls ∗ type_flags cls flags ∗
      uj_source p x ∗ uj_source q y ∗ uo_terminator x y s }}.
  Proof.
    iIntros (Hsame Hflag Hx Hy Hp Hq) "Hclient Hapi Hlib Hx Hy Hp Hq Hflags Hs Ht Hend".
    iPoseProof (unicode_same_type p q cls flags Hflag) as "[Hl Hr]".
    iPoseProof (uo_modeled with "Hlib") as "#Hm".
    iPoseProof (wp_client_compare_storage client api f e links p q s t
      ((object_type p cls ∗ object_type q cls ∗ type_flags cls flags) ∗ uo_terminator x y s)%I
      (uj_source p x ∗ uj_source q y)%I
      with "Hclient Hapi Hm [Hl Hr Hx Hy] [$Hp $Hq $Hflags $Hend] [$Hs $Ht]") as "Hrun"; last first.
    - iApply (wp_wand with "Hrun"). iIntros (v) "($ & (($ & $ & $) & $) & $ & $)".
    - iSplitL "Hl"; first by iApply uo_type_frame.
      iSplitL "Hr"; first by iApply uo_type_frame.
      case_bool_decide as Haddr; first by iPureIntro; apply Hsame.
      iExists x, y. iSplitL "Hx"; first by iFrame.
      iSplitL "Hy"; first by iFrame.
      iSplit; first by iApply ut_distinct. by iApply uo_anchor_end.
  Qed.

  Context {W O E : Type}.
  Variable model : text_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.

  Corollary wp_client_compare_modeled client api f e links :
    fntbl_entry client (Code.impl_client_compare api) -∗ uo_program api f e -∗ uo_models e -∗
    uo_inputs model runtime receiver e links -∗
    text_binary_spec model runtime receiver owned_ref CompareText client.
  Proof.
    iIntros "Hclient Hapi Hlib Hinputs".
    iApply (wp_client_compare with "Hclient Hapi [Hlib] Hinputs"). by iApply uo_modeled.
  Qed.
End Model.
