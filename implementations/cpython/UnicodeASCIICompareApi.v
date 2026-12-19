From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Text.
From SnakeEyes.CPython Require Import UnicodeClass UnicodeJoinSource UnicodeJoinText UnicodeSliceLoan
  CStringLength MemCompare UnicodeASCIIFrame UnicodeASCIILeft UnicodeASCIIOrder UnicodeASCII.
Require SnakeEyes.CPython.UnicodeReadCode.

Section API.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : text_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Definition uca_program api e :=
    (fntbl_entry api (uca_body e) ∗ strlen_bytes (uca_strlen e) ∗ mem_compare (uca_memcmp e) ∗
      fntbl_entry (uca_read e) UnicodeReadCode.impl_PyUnicode_READ)%I.

  Definition uca_inputs e links :=
    (□ ∀ p obj s w, ⌜string_view model w obj s⌝ -∗ receiver p obj -∗ runtime w None -∗
      ∃ x, ⌜uj_text x s ∧ ul_aligned (ui_payload p x) (ui_class x) ∧
        uca_consistent (class_width (ui_class x)) s⌝ ∗
        uca_entries e links x ∗ uj_source p x ∗ uca_last p x ∗
        (uj_source p x -∗ uca_last p x -∗ receiver p obj ∗ runtime w None))%I.

  (* Consistency with the contents-based API is only needed for
     strings containing U+0000. The lower-level theorem gives the
     actual width-based result even if this condition fails. *)
  Theorem wp_ascii_compare_api api e links :
    uca_program api e -∗ uca_inputs e links -∗
    bytes_spec model runtime receiver CompareASCII api.
  Proof.
    iIntros "(#Hapi & #Hstrlen & #Hcmp & #Hread) #Hinputs !>" (p q obj s bytes w Hascii).
    iIntros "[Hp %Hobj] (%bs & %Hq & Hstr) Hw". destruct Hq as [Hq [<- Hclean]].
    specialize (Hascii eq_refl). rewrite Forall_fmap in Hascii.
    iDestruct ("Hinputs" $! p obj s w with "[] Hp Hw") as
      (x) "(%Hx & Hentries & Hs & Hend & Hback)"; first done.
    destruct Hx as [Hx [Hlayout Hwidth]].
    iPoseProof (wp_PyUnicode_CompareWithASCIIString _ _ _ _ _ _ _ _ _
      Hx Hlayout Hq Hclean Hascii with "Hapi Hentries [] Hs Hend Hstr") as "Hrun".
    { rewrite /uca_services. destruct (uca_byte x); by iFrame "#". }
    iApply (wp_wand with "Hrun"). iIntros (v) "(%Hv & Hs & Hend & Hstr)".
    iDestruct ("Hback" with "Hs Hend") as "[Hp Hw]".
    iExists (uca_result (class_width (ui_class x)) s (byte_val <$> bs)).
    iSplit; first done. iFrame "Hp Hw". iSplitL "Hstr".
    - iExists bs. by iFrame.
    - iPureIntro. apply uca_result_agrees; last done. exact (uj_representable _ _ (proj1 (proj2 Hx))).
  Qed.
End API.
