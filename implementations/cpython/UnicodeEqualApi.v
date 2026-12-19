From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text StoredText.
From SnakeEyes.CAPI Require Import Binding CString Text StoredText.
From SnakeEyes.CPython Require Import UnicodeClass UnicodeJoinSource UnicodeJoinText
  UnicodeSliceLoan UnicodeStored UnicodeEqualFrame UnicodeEqualView UnicodeEqualStart
  UnicodeEqual UnicodeEqualClients MemCompareEntry CStringModel.
Require SnakeEyes.Iris.StoredText.

Local Open Scope Z_scope.

Section Inputs.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : text_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable mode : W -> O -> text_storage.

  (* Read the physical row and cache in the same logical state.
     The loan contains no premise about the comparison result. *)
  Definition ue_inputs e views data :=
    (□ ∀ p obj s w, ⌜string_view model w obj s⌝ -∗ receiver p obj -∗ runtime w None -∗
      ∃ x, ⌜uj_text x s ∧ ul_aligned (ui_payload p x) (ui_class x) ∧
        class_storage (ui_class x) = mode w obj⌝ ∗
        ue_entries e views data x ∗ uj_source p x ∗ ue_cache p x (utf8_cache model w obj) ∗
        (uj_source p x -∗ ue_cache p x (utf8_cache model w obj) -∗
           receiver p obj ∗ runtime w None))%I.

  Theorem ue_sized_stored api e views data :
    ue_models api e -∗ ue_readers e -∗ ue_inputs e views data -∗
    stored_sized_spec model runtime receiver mode api.
  Proof.
    iIntros "[#Hapi #Hcmp] #Hread #Hinputs !>" (p q i obj s bytes w Hi).
    iIntros "[Hp %Hobj] (%bs & %Hq & Hstr) Hw". destruct Hq as [Hq <-].
    iDestruct ("Hinputs" $! p obj s w with "[] Hp Hw") as
      (x) "(%Hx & Hentries & Hs & Hcache & Hback)"; first done.
    destruct Hx as [Hx [Hd Hmode]].
    iPoseProof (wp_memcmp with "Hcmp") as "#Hcompare".
    iPoseProof (wp_PyUnicode_EqualToUTF8AndSize _ _ _ _ _ _ _ _ _ _ _ _ Hx Hd Hi
      with "Hapi Hentries Hread Hcompare Hs Hcache Hstr") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "(%Hv & Hs & Hcache & Hstr)".
    iDestruct ("Hback" with "Hs Hcache") as "[Hp Hw]".
    iExists (stored_query model mode false w obj s (byte_val <$> bs)).
    iSplit.
    - iPureIntro. by rewrite /integer_value Hv /ue_result Hmode.
    - iFrame "Hp Hw". iSplitL "Hstr"; last done. iExists bs. by iFrame.
  Qed.

  (* The wrapper narrows the strlen result to Py_ssize_t. Put
     that representability requirement on the caller's buffer. *)
  Definition ue_cstring q bytes :=
    (⌜character_count bytes ∈ i64⌝ ∗ cstring q bytes)%I.

  Definition ue_terminated_spec api :=
    Iris.StoredText.stored_bytes_spec model runtime receiver ue_cstring mode false
      (caesium_binding (pair_expr api) integer_value).

  Theorem ue_terminated_stored api sized strlen e views data :
    ue_wrapped api sized strlen -∗ ue_models sized e -∗ ue_readers e -∗
    ue_inputs e views data -∗ ue_terminated_spec api.
  Proof.
    iIntros "[#Hapi #Hlen] [#Hsized #Hcmp] #Hread #Hinputs !>" (p q obj s bytes w _).
    iIntros "[Hp %Hobj] (%Hfit & %bs & %Hq & Hstr) Hw". destruct Hq as [Hq [<- Hclean]].
    have Hn := Hfit. rewrite /character_count length_fmap in Hn.
    iDestruct ("Hinputs" $! p obj s w with "[] Hp Hw") as
      (x) "(%Hx & Hentries & Hs & Hcache & Hback)"; first done.
    destruct Hx as [Hx [Hd Hmode]].
    iPoseProof (wp_memcmp with "Hcmp") as "#Hcompare".
    iPoseProof (wp_strlen with "Hlen") as "#Hstrlen".
    iPoseProof (wp_PyUnicode_EqualToUTF8 _ _ _ _ _ _ _ _ _ _ _ _ _ Hx Hd Hq Hclean Hn
      with "Hapi Hstrlen Hsized Hentries Hread Hcompare Hs Hcache Hstr") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "(%Hv & Hs & Hcache & Hstr)".
    iDestruct ("Hback" with "Hs Hcache") as "[Hp Hw]".
    iExists (stored_query model mode false w obj s (byte_val <$> bs)).
    iSplit.
    - iPureIntro. by rewrite /integer_value Hv /ue_result Hmode.
    - iFrame "Hp Hw". iSplitL "Hstr"; last done.
      iSplit; first done. iExists bs. by iFrame.
  Qed.
End Inputs.
