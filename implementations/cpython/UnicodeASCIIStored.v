From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text StoredText.
From SnakeEyes.CAPI Require Import Text StoredText.
From SnakeEyes.CPython Require Import UnicodeClass UnicodeJoinSource UnicodeJoinText UnicodeSliceLoan
  UnicodeASCIIFrame UnicodeASCIILeft UnicodeASCIIOrder UnicodeASCII UnicodeASCIIModel UnicodeStored.
Require SnakeEyes.Examples.Text.Code.

Section API.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : text_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Variable mode : W -> O -> text_storage.

  Definition uca_stored_inputs e links :=
    (□ ∀ p obj s w, ⌜string_view model w obj s⌝ -∗ receiver p obj -∗ runtime w None -∗
      ∃ x, ⌜uj_text x s ∧ ul_aligned (ui_payload p x) (ui_class x) ∧
        class_storage (ui_class x) = mode w obj⌝ ∗
        uca_entries e links x ∗ uj_source p x ∗ uca_last p x ∗
        (uj_source p x -∗ uca_last p x -∗ receiver p obj ∗ runtime w None))%I.

  (* The row is permitted to be wider than its current contents.
     The storage profile observes its layout at the time of the call. *)
  Theorem wp_client_compare_ascii_stored client api e links :
    fntbl_entry client (Code.impl_client_compare_ascii api) -∗ uca_models api e -∗
    uca_stored_inputs e links -∗ stored_bytes_spec model runtime receiver mode CompareASCII client.
  Proof.
    iIntros "#Hclient #Hmodels #Hinputs !>" (p q obj s bytes w Hascii).
    iIntros "[Hp %Hobj] (%bs & %Hq & Hstr) Hw". destruct Hq as [Hq [<- Hclean]].
    specialize (Hascii eq_refl). rewrite Forall_fmap in Hascii.
    iDestruct ("Hinputs" $! p obj s w with "[] Hp Hw") as
      (x) "(%Hx & Hentries & Hs & Hend & Hback)"; first done.
    destruct Hx as [Hx [Hlayout Hmode]].
    iPoseProof (wp_client_compare_ascii_row _ _ _ _ _ _ _ _ _ _
      Hx Hlayout Hq Hclean Hascii with "Hclient Hmodels Hentries Hs Hend Hstr") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "(%Hv & Hs & Hend & Hstr)".
    iDestruct ("Hback" with "Hs Hend") as "[Hp Hw]".
    iExists (stored_query model mode true w obj s (byte_val <$> bs)).
    iSplit.
    - iPureIntro. by rewrite /integer_value Hv uca_stored_result Hmode.
    - iFrame "Hp Hw". iSplitL "Hstr"; last done. iExists bs. by iFrame.
  Qed.
End API.
