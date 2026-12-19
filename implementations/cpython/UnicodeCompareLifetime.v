From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import TruthDispatch UnicodeClass UnicodeUnit UnicodeData
  UnicodeJoinSource UnicodeJoinText UnicodeTypeLoan UCS4Input UnicodeCopyLoops UnicodeTailSpan
  UnicodeComparePlan UnicodeCompareCase UnicodeCompareCheck UnicodeCompareLoan UnicodeCompareRows.

Local Open Scope Z_scope.

Section Lifetime.
  Context `{!refinedcG Σ}.
  Implicit Types (P R : iProp Σ).

  Definition uo_alive arm d : iProp Σ :=
    match arm with UOLoop _ => alloc_alive_loc d | _ => True%I end.

  (* Empty indirect left data need their own lifetime witness for the
     inline end-pointer comparison. All other cases are self-contained. *)
  Definition uo_anchor x y s R :=
    match ui_path x, uo_path x y with
    | IndirectData d, UOLoop _ => (⌜s = ([] : text)⌝ -∗ R -∗ alloc_alive_loc d)%I
    | _, _ => True%I
    end.

  Lemma uo_live_nonempty x y s R :
    s ≠ [] -> ⊢ uo_anchor x y s R.
  Proof.
    intros Hs. rewrite /uo_anchor. destruct (ui_path x), (uo_path x y); try done.
    by iIntros "%H".
  Qed.

  Lemma uo_live_compact x y s R ascii :
    ui_path x = CompactData ascii -> ⊢ uo_anchor x y s R.
  Proof. intros Hpath. by rewrite /uo_anchor Hpath. Qed.

  Lemma uo_lifetime p x y s α R :
    valid_pointer R p -∗ uo_anchor x y s R -∗ R -∗
    ui_payload p x ↦{α} uj_units (ui_class x) s -∗
    uo_alive (uo_path x y) (ui_payload p x).
  Proof.
    iIntros "#Hlive Hanchor HR Hbytes". rewrite /uo_anchor.
    destruct (uo_path x y); try done. rewrite /uo_alive. destruct s as [|n s].
    - rewrite /ui_payload. destruct (ui_path x).
      + iApply (alloc_alive_loc_mono p); first done. iDestruct ("Hlive" with "HR") as "[_ $]".
      + by iApply ("Hanchor" with "[] HR").
    - iApply (alloc_alive_loc_mono (source_at (ui_payload p x) (uo_width_of x) 0)); first done.
      iApply (cw_live with "Hbytes"). rewrite /character_count length_cons. lia.
  Qed.

  Lemma uo_alive_keep arm d R : uo_live arm d (R ∧ uo_alive arm d).
  Proof. destruct arm; try done. by iIntros "[_ $]". Qed.

  (* Keep half of the left payload until both reads return. That
     fraction suffices for liveness whenever the left text is nonempty. *)
  Lemma uo_loan_sources p q x y s t P R :
    uj_text x s -> uj_text y t ->
    ut_borrow p q x y P -∗ valid_pointer R p -∗ uo_anchor x y s R -∗
    uo_loan (ui_payload p x) (ui_payload q y) (uo_width_of x) (uo_width_of y) s t (P ∗ R).
  Proof.
    iIntros ([_ [_ Hx]] [_ [_ Hy]]) "#Hborrow #Hlive Hanchor [HP HR]".
    iDestruct ("Hborrow" with "HP") as (α β) "(Hs & Ht & Hback)".
    iEval (rewrite Hx Hy) in "Hback". iEval (rewrite Hx) in "Hs". iEval (rewrite Hy) in "Ht".
    iDestruct "Hs" as "[Hs Hextra]".
    iExists (α / 2)%Qp, β, ((R ∗ ui_payload p x ↦{α/2} uj_units (ui_class x) s) ∧
      uo_alive (uo_path x y) (ui_payload p x))%I.
    iSplit; first by iPureIntro; apply uo_alive_keep.
    iFrame "Hs Ht". iSplitL "HR Hextra Hanchor".
    - iSplit; first by iFrame. by iApply (uo_lifetime with "Hlive Hanchor HR Hextra").
    - iIntros "Hs Ht [[HR Hextra] _]". iFrame "HR".
      iApply ("Hback" with "[Hs Hextra] Ht"). by iSplitL "Hs".
  Qed.
End Lifetime.
