From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.CAPI Require Import Branch CString Number Unary.
From SnakeEyes.CPython Require Import Fields SizeDispatch Probe BufferRequest TypeName HashCode.

Local Open Scope string_scope.

Record hash_error := HashError {
  hash_type_error : loc;
  hash_message : loc;
  hash_report : loc
}.

Definition hash_failure_body e get :=
  impl_PyObject_HashNotImplemented (hash_type_error e) (hash_message e) get (hash_report e).

Definition hash_format := abstract_bytes "unhashable type: '%.200s'".
Definition hash_sentinel :=
  UnOp (CastOp (IntOp ssize_t)) (IntOp i32) (UnOp NegOp (IntOp i32) (Val (i2v 1 i32))).

Section HashFailure.
  Context `{!refinedcG Σ}.

  Lemma wp_hash_sentinel (Φ : val -> iProp Σ) :
    Φ (i2v (-1) ssize_t) -∗ WP hash_sentinel {{ Φ }}.
  Proof.
    iIntros "Hnext". rewrite /hash_sentinel. iApply wp_operand.
    iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
    iApply (wp_cast_int _ _ (i2v (-1) ssize_t) (-1)); [done|done|]. by iNext.
  Qed.

  Context {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable unhashable : O -> W -> E -> W -> Prop.

  (* The diagnostic reads PyExc_TypeError, the exact format array and
     the receiver's actual type name. CPython can enter this body with
     a pending exception when a Python descriptor failed. *)
  Definition hash_format_call e err : iProp Σ :=
    (□ ∀ p x w, receiver p x -∗ runtime w err -∗
      ∃ t name exc q bytes, ⌜has_layout_loc (hash_type_error e) void*⌝ ∗
        hash_type_error e ↦{q} val_of_loc exc ∗ object_type p t ∗
        ptr_field t struct__typeobject "tp_name" name ∗
        cstring name bytes ∗ cstring (hash_message e) hash_format ∗
        (hash_type_error e ↦{q} val_of_loc exc -∗ object_type p t -∗
          ptr_field t struct__typeobject "tp_name" name -∗
          cstring name bytes -∗ cstring (hash_message e) hash_format -∗
          WP Call (Val (hash_report e)) [Val exc;Val (hash_message e);Val name]
            {{ _, ∃ reason after, ⌜unhashable x w reason after⌝ ∗
              receiver p x ∗ runtime after (Some reason) }}))%I.

  Lemma wp_unhashable_at api e get p x w err :
    fntbl_entry api (hash_failure_body e get) -∗ fntbl_entry get impl_Py_TYPE -∗
    hash_format_call e err -∗ receiver p x -∗ runtime w err -∗
    WP call_ptr api p {{ unhashable_post runtime receiver unhashable p x w }}.
  Proof.
    iIntros "Hapi #Hget #Hformat Hp Hw".
    iDestruct ("Hformat" $! p x w with "Hp Hw") as
      (t name exc q bytes Hcell) "(Hcell & Htype & Hname & Hbytes & Hfmt & Hcall)".
    iApply (wp_unary with "Hapi"). iIntros (a Q Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iPoseProof (read_receiver_type _ a p t Ha with "Hget") as "#Hread".
    iApply (wp_type_name_call _ _ _ struct__typeobject _ _ _ _ _ _ _ ltac:(by eexists) Hcell
      with "Hread [$Ha $Htype] Hcell Hname"). iIntros "[Ha Htype] Hcell Hname".
    iApply (wp_wand with "(Hcall Hcell Htype Hname Hbytes Hfmt)").
    iIntros (v) "H". iDestruct "H" as (reason after Hreason) "[Hp Hw]".
    iApply wps_exprs. iApply step_fupd_intro; first done. iModIntro.
    wps_bind. iApply wp_hash_sentinel. iApply wps_return.
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iSplit; first done. iFrame "Hp". iExists reason, after. by iFrame.
  Qed.

  Theorem wp_PyObject_HashNotImplemented api e get :
    fntbl_entry api (hash_failure_body e get) -∗ fntbl_entry get impl_Py_TYPE -∗
    hash_format_call e None -∗ hash_not_implemented_spec runtime receiver unhashable api.
  Proof.
    iIntros "#Hapi #Hget #Hformat !>" (p x w) "Hp Hw".
    by iApply (wp_unhashable_at with "Hapi Hget Hformat Hp Hw").
  Qed.
End HashFailure.
