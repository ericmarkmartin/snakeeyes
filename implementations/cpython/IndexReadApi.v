From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed.
From SnakeEyes.CAPI Require Import Indexed Reference Array.
From SnakeEyes.CPython Require Import IndexedCode IndexBounds IndexError IndexLoans
  IndexRead IndexBorrow IndexStrong IndexedClients ReferenceCode Retain.

Section Read.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : array_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.
  Local Notation post := (array_read_post model runtime receiver owned live address).
  Local Notation spec := (array_read_spec model runtime receiver owned live address).
  Local Notation loans := (array_loans model runtime receiver live address).

  Definition read_entries access env api : iProp Σ :=
    (fntbl_entry api (read_body access env) ∗ array_checks env ∗
      match access with
      | ListStrong => fntbl_entry (idx_get_ref env) (list_ref_body env) ∗
          ∃ inc, fntbl_entry (idx_retain env) (impl__Py_NewRef inc) ∗ fntbl_entry inc impl_Py_INCREF
      | _ => emp
      end)%I.

  Definition read_errors kind env :=
    (index_globals runtime kind env ∗ index_setter model runtime kind env)%I.

  Definition read_promotion access :=
    match access with
    | ListStrong => borrowed_counts runtime owned live address
    | _ => emp%I
    end.

  Lemma wp_read_at_loan_guarded access env api p iv items o w i :
    val_to_Z iv ssize_t = Some i -> contents model (family access) w o = Some items ->
    read_entries access env api -∗ (⌜at_index items i = None⌝ -∗ read_errors (family access) env) -∗
    loans (family access) -∗ read_promotion access -∗
    index_guard (family access) (idx_valid env) i -∗ receiver p o -∗ runtime w None -∗
    WP call_index api p iv {{ post access p items o w i }}.
  Proof.
    iIntros (Hiv Hitems) "(Hfn & Hchecks & Hextra) Hmiss Hloans Hpromote Hvalid Hp Hw".
    destruct access.
    - by iApply (wp_borrow_at_loan_guarded _ _ _ _ _ _ ListPayload _ _ _ _ _ _ _ _ Hiv Hitems
        with "Hfn Hchecks Hloans Hmiss Hvalid Hp Hw").
    - iDestruct "Hextra" as "[Href Hretain]".
      iDestruct "Hretain" as (inc) "[Hnew Hinc]".
      iApply (wp_strong_at_loan_guarded _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hiv Hitems
        with "Hfn Hchecks Hloans Hmiss Href [Hnew Hinc Hpromote] Hvalid Hp Hw").
      by iApply (wp__Py_NewRef with "Hnew Hinc Hpromote").
    - by iApply (wp_borrow_at_loan_guarded _ _ _ _ _ _ TuplePayload _ _ _ _ _ _ _ _ Hiv Hitems
        with "Hfn Hchecks Hloans Hmiss Hvalid Hp Hw").
  Qed.

  Lemma wp_read_at_loan access env api p iv items o w i :
    val_to_Z iv ssize_t = Some i -> contents model (family access) w o = Some items ->
    read_entries access env api -∗ read_errors (family access) env -∗
    loans (family access) -∗ read_promotion access -∗
    index_guard (family access) (idx_valid env) i -∗ receiver p o -∗ runtime w None -∗
    WP call_index api p iv {{ post access p items o w i }}.
  Proof.
    iIntros (Hi Hitems) "Hfn Herr".
    iApply (wp_read_at_loan_guarded access env api p iv items o w i Hi Hitems
      with "Hfn [Herr]").
    by iIntros "_".
  Qed.

  Lemma wp_read_loan access env api :
    read_entries access env api -∗ read_errors (family access) env -∗
    loans (family access) -∗ read_promotion access -∗
    (□ ∀ i, index_guard (family access) (idx_valid env) i) -∗ spec access api.
  Proof.
    destruct access; iIntros "#Hfn #Herrors #Hloans #Hpromote #Hvalid !>"
      (p iv items o w i Hiv Hitems) "Hp Hw";
      iApply (wp_read_at_loan _ _ _ _ _ _ _ _ _ Hiv Hitems
        with "Hfn Herrors Hloans Hpromote [] Hp Hw"); by iApply "Hvalid".
  Qed.
End Read.
