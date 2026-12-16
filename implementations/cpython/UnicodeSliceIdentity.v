From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text.
From SnakeEyes.CAPI Require Import Unary Reference Text ObjectCall.
From SnakeEyes.CPython Require Import SizeDispatch TruthDispatch TypeChecks
  ReferenceCode ReferenceWrappers Retain UnicodeFromObject UnicodeSliceWhole.
Require SnakeEyes.CPython.ProtocolCode.

Local Open Scope Z_scope.

Section Identity.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : text_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.

  Definition ul_types f :=
    (□ ∀ p x s w, ⌜string_view model w x s⌝ -∗ receiver p x -∗ runtime w None -∗
      ∃ t R, ⌜p.2 ≠ 0 ∧ same_type t (uf_type f) = exact_string model w x⌝ ∗
        valid_pointer R t ∗ valid_pointer R (uf_type f) ∗ object_type p t ∗ R ∗
        (object_type p t -∗ R -∗ receiver p x ∗ runtime w None))%I.

  Definition ul_clones f :=
    (□ ∀ p x s w, ⌜string_view model w x s⌝ -∗ ⌜exact_string model w x = false⌝ -∗
      receiver p x -∗ runtime w None -∗
      WP call_ptr (uf_copy f) p {{ v, receiver p x ∗
        object_post runtime owned (from_object model x s w) v }})%I.

  Definition ul_whole_entries api f get inc :=
    (fntbl_entry api (ul_same_body f) ∗
      fntbl_entry get ProtocolCode.impl_Py_TYPE ∗
      fntbl_entry (uf_exact f) (ProtocolCode.impl_Py_IS_TYPE get) ∗
      fntbl_entry (uf_retain f) (impl__Py_NewRef inc) ∗ fntbl_entry inc impl_Py_INCREF)%I.

  (* Substring's internal whole-string helper implements the same
     exact-object contract as PyUnicode_FromObject on valid strings.
     Its comparison borrows both live type objects only once. *)
  Theorem wp_unchanged_api api f get inc :
    ul_whole_entries api f get inc -∗ ul_types f -∗
    argument_counts runtime receiver owned -∗ ul_clones f -∗
    from_object_spec model runtime receiver owned api.
  Proof.
    iIntros "(#Hfn & #Htype & #His & #Hnew & #Hinc) #Htypes #Hcounts #Hcopy !>"
      (p x s w) "[Hp %Hs] Hw".
    rewrite -object_resources_equiv.
    iDestruct ("Htypes" $! p x s w with "[] Hp Hw") as (t R [Hnz Hsame])
      "(Ht & Hbase & Htypecell & HR & Hclose)"; first done.
    iPoseProof (read_Py_IS_TYPE _ _ p with "Ht Hbase Htype His") as "#Htest".
    iEval (rewrite Hsame) in "Htest".
    iApply (wp_unicode_result_unchanged with "Hfn Htest [$Htypecell $HR]").
    iIntros "[Htypecell HR]". iDestruct ("Hclose" with "Htypecell HR") as "[Hp Hw]".
    destruct (exact_string model w x) eqn:Hexact.
    - iApply (wp_reference_inline _ _ _ _ _ (val_to_of_loc p) with "Hnew").
      iPoseProof ("Hcounts" with "[] Hp Hw") as "Hcount"; first done.
      iApply (wp_retain with "Hinc"). iApply (can_retain_mono with "Hcount").
      iIntros "($ & Howned & Hw)". iExists (Returned x), w.
      iSplit; first by rewrite /from_object Hexact.
      iFrame "Hw". iExists p. by iFrame; rewrite val_to_of_loc.
    - by iApply ("Hcopy" with "[] [] Hp Hw").
  Qed.
End Identity.
