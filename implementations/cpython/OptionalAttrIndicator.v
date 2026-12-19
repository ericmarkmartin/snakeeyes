From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Exception.
From SnakeEyes.CPython Require Import ExceptionCode Thread Indicator
  OptionalAttrFrame OptionalAttrExit.

Local Open Scope Z_scope.

Definition attr_null_code {E : Type} (err : option E) : Z :=
  match err with None => 0 | Some _ => -1 end.

Section Indicator.
  Context `{!refinedcG Σ}.
  Context {W E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable exception_type : W -> E -> loc.

  (* The indicator type is borrowed. Only its presence contributes
     to the status and the same exception instance stays installed. *)
  Definition attr_probe e :=
    (□ ∀ w err, runtime w err -∗ attr_indicator e
      (λ v, ⌜val_to_Z v i32 = Some (attr_null_code err)⌝ ∗ runtime w err))%I.

  Lemma attr_probe_from e t :
    occurred_spec runtime exception_type (oa_occurred e) -∗
    indicator_access runtime exception_type t -∗ attr_probe e.
  Proof.
    iIntros "#Hread #Hview !>" (w err) "Hw".
    iApply (wp_wand with "(Hread Hw)"). iIntros (v) "[%Hv Hw]".
    destruct err as [exc|].
    - destruct Hv as [Hv Hnz].
      iDestruct (indicator_bounds runtime exception_type t w exc with "Hview Hw") as "#Hb".
      iExists (exception_type w exc). iSplit; first done.
      iSplitR; first by iApply wp_if_precond_alloc. iFrame.
      rewrite /attr_null_status bool_decide_true; [done|by intros Hx; rewrite Hx in Hnz].
    - iExists NULL_loc. iSplit; first done. iSplitR; first iApply wp_if_precond_null.
      iFrame. rewrite /attr_null_status bool_decide_false; [done|naive_solver].
  Qed.

  Lemma wp_attr_probe e current get tls t :
    fntbl_entry (oa_occurred e) (impl_PyErr_Occurred current get) -∗
    fntbl_entry current (impl__PyErr_Occurred (oa_type e)) -∗
    fntbl_entry (oa_type e) impl_Py_TYPE -∗
    fntbl_entry get (impl__PyThreadState_GET tls) -∗
    thread_access runtime tls t -∗ indicator_access runtime exception_type t -∗
    attr_probe e.
  Proof.
    iIntros "#Hapi #Hcurrent #Htype #Hget #Htls #Hview".
    iApply (attr_probe_from e t with "[] Hview").
    iApply (wp_PyErr_Occurred _ _ _ _ _ _ t with "Hapi Hcurrent Htype [] Hview").
    by iApply (wp__PyThreadState_GET with "Hget Htls").
  Qed.
End Indicator.
