From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Iteration IteratorObjects IteratorDispatch.
From SnakeEyes.CAPI Require Import Iteration.
From SnakeEyes.CPython Require Import TypeError GetIterCode GetIterFrame GetIterBranches
  GetIterSlot GetIterMissing.

Section Acquisition.
  Context `{!refinedcG Σ} {W O S E : Type}.
  Variable m : iteration_protocol W O S E.
  Variable code : S -> addr.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned cursor_ref : loc -> O -> iProp Σ.
  Variable e : getiter_symbols.
  Local Notation lookup := (iteration_slot m).
  Local Notation caps := (features (iterator_objects m)).

  Definition iterator_slot_access k : iProp Σ :=
    (□ ∀ p x w, receiver p x -∗ runtime w None -∗ ∃ t table,
      let fields := gi_fields k p t table (code <$> lookup k w x) in
      fields ∗ (fields -∗ receiver p x ∗ runtime w None))%I.

  Definition getiter_entries k : iProp Σ :=
    (iterator_slot_access k ∗ iterator_callbacks m code runtime receiver owned k ∗
      iterator_validation m runtime owned cursor_ref e k ∗
      missing_iterator_entries m runtime receiver cursor_ref e k)%I.

  Theorem wp_getiter_body k api :
    fntbl_entry api (getiter_body e k) -∗ getiter_entries k -∗
    get_iter_spec runtime receiver cursor_ref caps lookup (iterator_route m) k api.
  Proof.
    iIntros "#Hfn (#Haccess & #Hcallbacks & #Hvalidate & #Hmissing) !>" (p x w) "Hp Hw".
    iDestruct ("Haccess" with "Hp Hw") as (t table) "[Hfields Hclose]".
    iPoseProof "Hvalidate" as "[#Htype _]".
    iApply (wp_getiter_dispatch with "Hfn Htype Hfields").
    iIntros (f Ha) "Hready Hfields". iDestruct ("Hclose" with "Hfields") as "[Hp Hw]".
    destruct (lookup k w x) as [s|] eqn:Hslot.
    - by iApply (wps_gi_slot m code runtime receiver owned cursor_ref e k f p x w s Ha Hslot
        with "Hcallbacks Hvalidate Hp Hw Hready").
    - by iApply (wps_gi_no_slot m runtime receiver cursor_ref e k f p x w Ha Hslot
        with "Htype Hmissing Hp Hw Hready").
  Qed.

  Theorem wp_PyObject_GetIter api :
    fntbl_entry api (getiter_body e Synchronous) -∗ getiter_entries Synchronous -∗
    get_iter_spec runtime receiver cursor_ref caps lookup (iterator_route m) Synchronous api.
  Proof. exact (wp_getiter_body Synchronous api). Qed.

  Theorem wp_PyObject_GetAIter api :
    fntbl_entry api (getiter_body e Asynchronous) -∗ getiter_entries Asynchronous -∗
    get_iter_spec runtime receiver cursor_ref caps lookup (iterator_route m) Asynchronous api.
  Proof. exact (wp_getiter_body Asynchronous api). Qed.
End Acquisition.
