From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Stack Branch.
From SnakeEyes.CPython Require Import Fields SizeDispatch TruthDispatch Probe TypeChecks CFunctionCode.
Local Open Scope string_scope.

Inductive getter := GetCode | GetSelf | GetFlags.

Record getter_env := GetterEnv {
  getter_base : loc;
  getter_file : loc;
  getter_check : loc;
  getter_is_type : loc;
  getter_type : loc;
  getter_subtype : loc;
  getter_bad : loc;
}.

Definition getter_body k env helper :=
  match k with
  | GetCode => impl_PyCFunction_GetFunction
  | GetSelf => impl_PyCFunction_GetSelf
  | GetFlags => impl_PyCFunction_GetFlags
  end (getter_base env) (getter_file env) helper (getter_check env) (getter_bad env).

Definition getter_line k : Z :=
  match k with GetCode => 121 | GetSelf => 131 | GetFlags => 141 end.

Definition getter_sentinel k : val :=
  match k with GetFlags => i2v (-1) i32 | _ => val_of_loc NULL_loc end.

Definition getter_failure k env :=
  Call (Val (getter_bad env)) [Val (getter_file env); Val (i2v (getter_line k) i32)].

(* A common control-flow graph, checked by conversion against each
   extracted getter. The two pointer results have a null error sentinel. *)
Definition getter_graph k env (helper : loc) : function := {|
  f_args := [("op", void*)]; f_local_vars := []; f_init := "#0";
  f_code := (
    <[ "#0" :=
      if{IntOp i32, Some "#1"}: BinOp (EqOp i32) (IntOp i32) (IntOp i32) (Val (i2v 0 i32))
        (Call (Val (getter_check env)) [@{expr} UnOp (CastOp PtrOp) PtrOp (use{PtrOp} "op");
          &(Val (getter_base env)) ])
      then Goto "#2" else Goto "#3"
    ]> $
    <[ "#1" :=
      Return (Call (Val helper) [@{expr} UnOp (CastOp PtrOp) PtrOp (use{PtrOp} "op") ])
    ]> $
    <[ "#2" :=
      expr: getter_failure k env ;
      Return (match k with GetFlags => UnOp NegOp (IntOp i32) (i2v 1 i32) | _ => Val NULL_loc end)
    ]> $
    <[ "#3" := Goto "#1" ]> $∅)%E
|}.

Lemma getter_shape k env helper : getter_body k env helper = getter_graph k env helper.
Proof. by destruct k. Qed.

Section Check.
  Context `{!refinedcG Σ}.

  Definition check_code env : iProp Σ :=
    (fntbl_entry (getter_type env) impl_Py_TYPE ∗
     fntbl_entry (getter_is_type env) (impl_Py_IS_TYPE (getter_type env)) ∗
     fntbl_entry (getter_check env)
       (impl_PyObject_TypeCheck (getter_subtype env) (getter_is_type env) (getter_type env)))%I.

  Definition getter_type_view env h ok : iProp Σ :=
    (∃ t, object_type h t ∗ family_view t (getter_base env) (getter_subtype env) ok)%I.

  Lemma wp_checked_getter env k api helper h (ok : bool) (Φ : val -> iProp Σ) :
    fntbl_entry api (getter_body k env helper) -∗ check_code env -∗ getter_type_view env h ok -∗
    (getter_type_view env h ok -∗
      if ok then WP call_ptr helper h {{ Φ }}
      else WP getter_failure k env {{ _, Φ (getter_sentinel k) }}) -∗
    WP call_ptr api h {{ Φ }}.
  Proof.
    rewrite getter_shape. iIntros "Hapi (#Htype & #His & #Hcheck) Hview Hnext".
    iDestruct "Hview" as (t) "[Hobj Hfamily]".
    iApply (wp_pointer_blocks "op" with "Hapi"); [done|done|done|].
    iIntros (a Ha) "Ha". iApply wps_goto; first by rewrite /pointer_blocks lookup_fmap /=.
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_right_operand. iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local a h Ha) as "#Hlocal".
    iPoseProof (read_cast with "Hlocal") as "#Harg".
    iApply ("Harg" with "Ha"). iIntros "Ha". iApply @wp_value.
    iPoseProof (read_PyObject_TypeCheck _ _ _ _ h t (getter_base env) ok
      with "Htype His Hcheck") as "#Hfamilycheck".
    iApply ("Hfamilycheck" with "[$Hobj $Hfamily]"). iIntros (v Hv) "[Hobj Hfamily]".
    iApply (wp_int_eq _ _ _ 0 (bool_to_Z ok)); [done|done|]. iNext.
    iApply (wps_if _ _ _ _ _ _ _ _ (i2v_bool_Some _ _)).
    iPoseProof ("Hnext" with "[Hobj Hfamily]") as "Hnext"; first by iExists t; iFrame.
    destruct ok.
    - iApply wps_goto; first by rewrite /pointer_blocks lookup_fmap /=.
      iNext. rewrite /subst_stmt /subst_l /subst /=.
      iApply wps_goto; first by rewrite /pointer_blocks lookup_fmap /=.
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply wp_call_bind. iApply @wp_value. simpl. iApply ("Harg" with "Ha"). iIntros "Ha".
      iApply (wp_wand with "Hnext"). iIntros (r) "Hr". iApply wps_return.
      iFrame "Hr". by iApply (forget_pointer with "Ha").
    - iApply wps_goto; first by rewrite /pointer_blocks lookup_fmap /=.
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply (wp_wand with "Hnext"). iIntros (r) "Hr".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      destruct k; rewrite /subst /=; try by iApply wps_return; iFrame.
      wps_bind. iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
      iApply wps_return. by iFrame.
  Qed.

  (* Exact builtins take the short branch of PyObject_TypeCheck.
     A subtype body is unnecessary in this representation. *)
  Lemma exact_getter_type env h :
    object_type h (getter_base env) -∗ loc_in_bounds (getter_base env) 0 -∗
    alloc_alive_loc (getter_base env) -∗ getter_type_view env h true.
  Proof.
    iIntros "Hobj #Hbounds Halive".
    iExists (getter_base env). iFrame "Hobj".
    iExists (alloc_alive_loc (getter_base env)), false. iFrame "Halive".
    have Heq : same_type (getter_base env) (getter_base env) = true
      by rewrite /same_type bool_decide_true.
    rewrite Heq. iSplit; first done.
    iSplit; first by iIntros "!> $".
    iSplit; first by iIntros "!> $".
    iIntros "!> %Hfalse". discriminate.
  Qed.
End Check.
