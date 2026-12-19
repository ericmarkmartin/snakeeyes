From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack.
Local Open Scope string_scope.

(* Shapes of Limited API inline wrappers. The matching generated
   function-table entries are obligations at each call site. *)
Definition inline_count (target : loc) :=
  unary_function "op"
    (expr: (Call (Val target) [@{expr} use{PtrOp} ("op") ]); Return (VOID))%E.

Definition inline_reference (target : loc) :=
  unary_function "obj"
    (expr: (Call (Val target) [@{expr} use{PtrOp} ("obj") ]);
     Return (use{PtrOp} ("obj")))%E.

Section Header.
  Context `{!refinedcG Σ}.

  Lemma wp_inline_count api target p (Φ : val -> iProp Σ) :
    fntbl_entry api (inline_count target) -∗
    WP call_ptr target p {{ _, Φ VOID }} -∗ WP call_ptr api p {{ Φ }}.
  Proof.
    iIntros "Hfn Hcall". iApply (wp_unary with "Hfn").
    iIntros (a blocks Ha) "Ha". rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply (wp_call_pointer with "Ha"); first done. iIntros "Ha".
    iApply (wp_wand with "Hcall"). iIntros (ignored) "Hpost".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    iApply wps_return. iFrame "Hpost". by iApply (forget_pointer with "Ha").
  Qed.

  Lemma wp_inline_reference api target p (Φ : val -> iProp Σ) :
    fntbl_entry api (inline_reference target) -∗
    WP call_ptr target p {{ _, Φ (val_of_loc p) }} -∗ WP call_ptr api p {{ Φ }}.
  Proof.
    iIntros "Hfn Hcall". iApply (wp_unary with "Hfn").
    iIntros (a blocks Ha) "Ha". rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply (wp_call_pointer with "Ha"); first done. iIntros "Ha".
    iApply (wp_wand with "Hcall"). iIntros (ignored) "Hpost".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    wps_bind. iApply (wp_ptr_local with "Ha"); first done. iIntros "Ha".
    iApply wps_return. iFrame "Hpost". by iApply (forget_pointer with "Ha").
  Qed.

  (* In the 3.13 Limited API, Py_NewRef calls _Py_NewRef, which
     invokes the header's Py_INCREF and then imports _Py_IncRef. *)
  Lemma wp_inline_newref api header abi p (Φ : val -> iProp Σ) :
    fntbl_entry api (inline_reference header) -∗
    fntbl_entry header (inline_count abi) -∗
    WP call_ptr abi p {{ _, Φ (val_of_loc p) }} -∗ WP call_ptr api p {{ Φ }}.
  Proof.
    iIntros "Hfn Hheader Hcall". iApply (wp_inline_reference with "Hfn").
    by iApply (wp_inline_count with "Hheader Hcall").
  Qed.
End Header.
