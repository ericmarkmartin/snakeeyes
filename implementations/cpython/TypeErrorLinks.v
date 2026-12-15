From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Length IterSearch.
From SnakeEyes.CAPI Require Import CString.
From SnakeEyes.CPython Require Import SizeDispatch Size
  IterSearchFrame IterSearchDiagnose GetIterCode TypeError.

Section Links.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable e : type_error_symbols.

  Variable fail : diagnostic -> O -> W -> E -> W -> Prop.

  Definition size_diagnostic_fields : iProp Σ :=
    (□ ∀ msg d p x w, format_literal runtime msg d -∗ receiver p x -∗ runtime w None -∗
      type_error_fields e msg (diagnostic_bytes d) p
        (∃ reason after, ⌜fail d x w reason after⌝ ∗ receiver p x ∗ runtime after (Some reason)))%I.

  Lemma wp_size_type_error api :
    fntbl_entry api (type_error_body e) -∗ fntbl_entry (te_type e) impl_Py_TYPE -∗
    size_diagnostic_fields -∗ type_error_spec fail runtime receiver api.
  Proof.
    iIntros "#Hfn #Htype #Hfields !>" (msg d p x w) "Hformat Hp Hw".
    by iApply (wp_type_error with "Hfn Htype (Hfields Hformat Hp Hw)").
  Qed.

  Context {S : Type}.
  Variable protocol : search_protocol W O S E.
  Variable env : scan_symbols.

  Definition search_diagnostic_fields : iProp Σ :=
    (□ ∀ p x w old, ⌜search_type_error protocol old = true⌝ -∗
      receiver p x -∗ runtime w (Some old) -∗
      type_error_fields e (sc_type_message env) not_iterable_bytes p
        (receiver p x ∗ ∃ reason after, ⌜not_iterable protocol x old w reason after⌝ ∗
          runtime after (Some reason)))%I.

  Lemma wp_search_type_error :
    fntbl_entry (sc_diagnose env) (type_error_body e) -∗
    fntbl_entry (te_type e) impl_Py_TYPE -∗
    search_diagnostic_fields -∗ scan_not_iterable protocol runtime receiver env.
  Proof.
    iIntros "#Hfn #Htype #Hfields !>" (p x w old Hmatch) "Hp Hw".
    iDestruct ("Hfields" with "[] Hp Hw") as (q exc t name text Hcell)
      "(Hcell & Hobj & Hname & Htext & Hmsg & Hcall)"; first done.
    iFrame "Hmsg". iIntros "Hmsg".
    iApply (wp_wand with "[Hcell Hobj Hname Htext Hmsg Hcall]").
    - iApply (wp_type_error _ _ _ not_iterable_bytes with "Hfn Htype [Hcell Hobj Hname Htext Hmsg Hcall]").
      iExists q, exc, t, name, text. by iFrame.
    - by iIntros (v) "[_ $]".
  Qed.
End Links.
