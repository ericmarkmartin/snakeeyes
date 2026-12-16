From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import Fields ReserveCells UCS4Widen GCHeader
  ObjectDropCode ObjectDropType.

Local Open Scope string_scope.

Definition free_return get a arg :=
  (expr: Call (use{PtrOp} ((LValue (drop_type get a)) at{struct__typeobject} "tp_free")) [arg];
    Return VOID)%E.

Section Dealloc.
  Context `{!refinedcG Σ}.
  Implicit Types (P Q : iProp Σ).

  (* Common tail of object and compact-storage destructors. The
     argument can be a plain local read or a cast to void *. *)
  Lemma wps_type_free get free a p t arg P Q (blocks : gmap string stmt) Ψ :
    reads_ptr P (call_ptr get p) t -∗ reads_ptr (pointer_word a p) arg p -∗
    pointer_word a p -∗ P -∗ free_slot t free -∗
    (P -∗ free_slot t free -∗ WP call_ptr free p {{ _, Q }}) -∗
    (a ↦|void*| -∗ Q -∗ Ψ VOID) -∗
    WPs free_return get a arg {{ blocks, Ψ }}.
  Proof.
    iIntros "#Hget #Harg Ha HP Hfree Hcb Hnext".
    rewrite /free_return. wps_bind. iApply wp_call_bind.
    iPoseProof (read_drop_type _ a with "Hget") as "#Htype".
    iPoseProof (read_field _ _ _ struct__typeobject "tp_free" free
      ltac:(by eexists) with "Htype") as "#Hslot".
    iApply ("Hslot" with "[$Ha $HP $Hfree]"). iIntros "[[Ha HP] Hfree]". simpl.
    iApply ("Harg" with "Ha"). iIntros "Ha".
    iApply (wp_wand with "(Hcb HP Hfree)"). iIntros (r) "HQ".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    iApply wps_return. iApply ("Hnext" with "[Ha] HQ"). by iApply forget_word.
  Qed.

  (* object_dealloc reads the current type and the current tp_free.
     Hand both fields to that callback before it runs. *)
  Theorem wp_object_dealloc_from api get free p t P Q :
    fntbl_entry api (impl_object_dealloc get) -∗ reads_ptr P (call_ptr get p) t -∗
    P -∗ free_slot t free -∗
    (P -∗ free_slot t free -∗ WP call_ptr free p {{ _, Q }}) -∗
    WP call_ptr api p {{ _, Q }}.
  Proof.
    iIntros "Hfn #Hget HP Hfree Hcb".
    iApply (wp_unary with "Hfn"). iIntros (a blocks Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /=.
    iApply (wps_type_free with "Hget [] [$Ha] HP Hfree Hcb");
      [iApply read_cursor|done|by iIntros "$ $"].
  Qed.

  Corollary wp_object_dealloc api get free p t Q :
    fntbl_entry api (impl_object_dealloc get) -∗ fntbl_entry get impl_Py_TYPE -∗
    type_word p t -∗ free_slot t free -∗
    (type_word p t -∗ free_slot t free -∗ WP call_ptr free p {{ _, Q }}) -∗
    WP call_ptr api p {{ _, Q }}.
  Proof.
    iIntros "Hfn Hget Hword Hfree Hcb".
    iApply (wp_object_dealloc_from with "Hfn [Hget] Hword Hfree Hcb").
    by iApply wp_Py_TYPE_word.
  Qed.
End Dealloc.
