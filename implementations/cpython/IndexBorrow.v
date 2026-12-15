From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed.
From SnakeEyes.CAPI Require Import Indexed Reference Array.
From SnakeEyes.CPython Require Import Fields IndexedCode
  IndexBounds IndexFields IndexLoans IndexError IndexRead.

Local Open Scope string_scope.

Definition borrowed_access kind :=
  match kind with ListPayload => ListBorrow | TuplePayload => TupleBorrow end.

Lemma borrowed_family kind : family (borrowed_access kind) = kind.
Proof. by destruct kind. Qed.

Local Lemma borrowed_paths kind env a b :
  let blocks := index_blocks (borrow_body kind env) a b in
  blocks !! "#0" = Some (check_array kind env a) /\
  blocks !! "#6" = Some (Goto "#1") /\
  blocks !! "#1" = Some (check_bounds kind env a b "#2" "#3" "#4") /\
  blocks !! "#3" = Some (expr: set_index_error kind env; Return (Val NULL_loc))%E /\
  blocks !! "#4" = Some (Goto "#2") /\
  blocks !! "#2" = Some (Return (item_expr kind a b)).
Proof. destruct kind; repeat split; done. Qed.

Section Borrow.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : array_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  Local Notation loans := (array_loans model runtime receiver live address).
  Local Notation heap := (array_heap model runtime receiver live address).
  Local Notation post := (array_read_post model runtime receiver owned_ref live address).
  Local Notation spec := (array_read_spec model runtime receiver owned_ref live address).

  Definition index_dependencies kind env : iProp Σ :=
    (array_checks env ∗ heap kind ∗ index_globals runtime kind env ∗
      index_setter model runtime kind env)%I.

  Lemma read_miss access p items o w i :
    at_index items i = None ->
    receiver p o -∗ raised_index model runtime w -∗
    post access p items o w i (val_of_loc NULL_loc).
  Proof.
    iIntros (Hnone) "Hp Herr". iDestruct "Herr" as (e after Hfail) "Hw".
    iFrame "Hp". iExists (Raised e), after. iSplit; first by iPureIntro; apply ReadMiss.
    iFrame "Hw". destruct access; simpl; rewrite val_to_of_loc; done.
  Qed.

  Lemma read_hit access p items o w i x :
    at_index items i = Some x ->
    borrowed live address w (Some x) (val_of_loc (address w x)) ->
    receiver p o -∗ runtime w None -∗
    (if access is ListStrong then owned_ref (address w x) x else emp) -∗
    post access p items o w i (val_of_loc (address w x)).
  Proof.
    iIntros (Hx Hlive) "Hp Hw Href".
    iFrame "Hp". iExists (Returned x), w. iSplit; first by iPureIntro; apply ReadHit.
    iFrame "Hw". iSplit; first done. destruct access; try done.
    iExists (address w x). iFrame "Href". iPureIntro. by destruct Hlive as [_ Hlive].
  Qed.

  Lemma wp_borrow_at_loan_guarded kind env api p iv items o w i :
    val_to_Z iv ssize_t = Some i -> contents model kind w o = Some items ->
    fntbl_entry api (borrow_body kind env) -∗ array_checks env -∗ loans kind -∗
    (⌜at_index items i = None⌝ -∗ index_globals runtime kind env ∗
      index_setter model runtime kind env) -∗
    index_guard kind (idx_valid env) i -∗ receiver p o -∗ runtime w None -∗
    WP call_index api p iv {{ post (borrowed_access kind) p items o w i }}.
  Proof.
    iIntros (Hi Hitems) "Hfn #Hchecks #Hheap Hmiss Hvalid Hp Hw".
    iApply (wp_index_frame _ _ _ _ i with "Hfn"); [by destruct kind|by destruct kind|by destruct kind|done|].
    iIntros (a b Ha Hb) "Ha Hb".
    destruct (borrowed_paths kind env a b) as (H0 & H6 & H1 & H3 & H4 & H2).
    iApply wps_goto; [exact H0|iNext].
    iApply (wps_array_check_loan _ _ _ _ _ kind env a p o w items _ _ Ha Hitems
      with "Hchecks Hheap Hp Hw Ha"). iIntros "Hp Hw Ha".
    iApply wps_goto; [exact H6|iNext]. iApply wps_goto; [exact H1|iNext].
    iApply (wps_bounds_check_loan _ _ _ _ _ kind env a b _ _ _ p iv i o w items _ _
      Ha Hb Hi Hitems with "Hchecks Hvalid Hheap Hp Hw Ha Hb").
    iIntros "Hp Hw Ha Hb". destruct (at_index items i) as [x|] eqn:Hx.
    - iApply wps_goto; [exact H4|iNext]. iApply wps_goto; [exact H2|iNext].
      wps_bind. iApply (wp_array_item_loan _ _ _ _ _ kind a b p iv i o w items x _
        Ha Hb Hi Hitems Hx with "Hheap Hp Hw Ha Hb").
      iIntros (Hlive) "_ Hp Hw Ha Hb". iApply wps_return.
      iDestruct (forget_index _ _ _ _ _ Ha Hb Hi with "Ha Hb") as "[Ha Hb]".
      iFrame "Ha Hb". iApply (read_hit _ _ _ _ _ _ _ Hx Hlive with "Hp Hw").
      by destruct kind.
    - iApply wps_goto; [exact H3|iNext].
      iDestruct ("Hmiss" with "[]") as "[Hglobals Hsetter]"; first done.
      iApply (wps_index_error _ _ _ _ _ _ _ with "Hglobals Hsetter Hw").
      iIntros "Herr". iDestruct (forget_index _ _ _ _ _ Ha Hb Hi with "Ha Hb") as "[Ha Hb]".
      iFrame "Ha Hb". by iApply (read_miss _ _ _ _ _ _ Hx with "Hp Herr").
  Qed.

  Lemma wp_borrow_at_loan kind env api p iv items o w i :
    val_to_Z iv ssize_t = Some i -> contents model kind w o = Some items ->
    fntbl_entry api (borrow_body kind env) -∗ array_checks env -∗ loans kind -∗
    index_globals runtime kind env -∗ index_setter model runtime kind env -∗
    index_guard kind (idx_valid env) i -∗ receiver p o -∗ runtime w None -∗
    WP call_index api p iv {{ post (borrowed_access kind) p items o w i }}.
  Proof.
    iIntros (Hi Hitems) "Hfn Hchecks Hheap Hglobals Hsetter".
    iApply (wp_borrow_at_loan_guarded kind env api p iv items o w i Hi Hitems
      with "Hfn Hchecks Hheap [Hglobals Hsetter]").
    iIntros "_". by iFrame.
  Qed.

  Lemma wp_borrow_at kind env api p iv items o w i :
    val_to_Z iv ssize_t = Some i -> contents model kind w o = Some items ->
    fntbl_entry api (borrow_body kind env) -∗ index_dependencies kind env -∗
    index_guard kind (idx_valid env) i -∗ receiver p o -∗ runtime w None -∗
    WP call_index api p iv {{ post (borrowed_access kind) p items o w i }}.
  Proof.
    iIntros (Hi Hitems) "Hfn (Hchecks & Hheap & Hglobals & Hsetter)".
    iApply (wp_borrow_at_loan kind env api p iv items o w i Hi Hitems
      with "Hfn Hchecks [Hheap] Hglobals Hsetter").
    by iApply (array_heap_loans with "Hheap").
  Qed.

  Lemma wp_PyTuple_GetItem env api :
    fntbl_entry api (borrow_body TuplePayload env) -∗
    index_dependencies TuplePayload env -∗ spec TupleBorrow api.
  Proof.
    iIntros "#Hfn #Hdeps !>" (p iv items o w i Hi Hitems) "Hp Hw".
    by iApply (wp_borrow_at TuplePayload env api p iv items o w i Hi Hitems
      with "Hfn Hdeps [] Hp Hw").
  Qed.

  Lemma wp_PyList_GetItem env api :
    fntbl_entry api (borrow_body ListPayload env) -∗
    index_dependencies ListPayload env -∗
    (□ ∀ i, valid_index_at (idx_valid env) i) -∗ spec ListBorrow api.
  Proof.
    iIntros "#Hfn #Hdeps #Hvalid !>" (p iv items o w i Hi Hitems) "Hp Hw".
    iApply (wp_borrow_at ListPayload env api p iv items o w i Hi Hitems
      with "Hfn Hdeps [] Hp Hw"). by iApply "Hvalid".
  Qed.

  Lemma wp_PyList_GetItem_nonnegative env api p iv items o w i :
    val_to_Z iv ssize_t = Some i -> (0 <= i)%Z ->
    contents model ListPayload w o = Some items ->
    fntbl_entry api (borrow_body ListPayload env) -∗
    index_dependencies ListPayload env -∗ fntbl_entry (idx_valid env) impl_valid_index -∗
    receiver p o -∗ runtime w None -∗
    WP call_index api p iv {{ post ListBorrow p items o w i }}.
  Proof.
    iIntros (Hi Hnonnegative Hitems) "Hfn Hdeps Hvalid Hp Hw".
    iApply (wp_borrow_at ListPayload env api p iv items o w i Hi Hitems
      with "Hfn Hdeps [Hvalid] Hp Hw").
    by iApply (wp_valid_index_nonnegative with "Hvalid").
  Qed.
End Borrow.
