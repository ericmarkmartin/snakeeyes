From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import MethodDef.
From SnakeEyes.CAPI Require Import Stack VectorCount.
From SnakeEyes.CPython Require Import BuiltinVectorCode VectorDispatchFrame VectorExport.

Local Open Scope string_scope.

Record builtin_vector_symbols := {
  bv_thread : loc;
  bv_nargs : loc;
  bv_keywords : loc;
  bv_tuple_size : loc;
  bv_enter : loc;
  bv_guard : loc;
  bv_leave : loc;
  bv_get_code : loc;
  bv_get_self : loc;
  bv_context : loc;
  bv_type_error : loc;
  bv_keyword_msg : loc;
  bv_noargs_msg : loc;
  bv_onearg_msg : loc;
  bv_report_keywords : loc;
  bv_report_arity : loc;
  bv_function_str : loc;
  bv_drop : loc
}.

Definition bv_keywords_body env :=
  impl_cfunction_check_kwargs (bv_type_error env) (bv_keyword_msg env)
    (bv_tuple_size env) (bv_drop env) (bv_function_str env) (bv_report_keywords env).

Definition bv_enter_body env :=
  impl_cfunction_enter_call (bv_context env) (bv_get_code env) (bv_guard env).

Definition bv_arity_message env (one : bool) :=
  if one then bv_onearg_msg env else bv_noargs_msg env.

Definition bv_kind (one : bool) := if one then OneArg else NoArgs.

Definition bv_body env (one : bool) :=
  (if one then impl_cfunction_vectorcall_O else impl_cfunction_vectorcall_NOARGS)
    (bv_type_error env) (bv_arity_message env one) (bv_get_self env) (bv_drop env)
    (bv_function_str env) (bv_thread env) (bv_nargs env) (bv_leave env) (bv_keywords env)
    (bv_enter env) (bv_report_arity env).

Record builtin_vector_frame := BuiltinVectorFrame {
  bf_base : vector_args_frame;
  bf_result : loc;
  bf_n : loc;
  bf_text : loc;
  bf_meth : loc;
  bf_thread : loc
}.

Definition bf_layout f :=
  va_layout (bf_base f) /\ has_layout_loc (bf_result f) void* /\
  has_layout_loc (bf_n f) (it_layout i64) /\ has_layout_loc (bf_text f) void* /\
  has_layout_loc (bf_meth f) void* /\ has_layout_loc (bf_thread f) void*.

Definition bf_blocks env one f :=
  va_blocks (bv_body env one) (bf_base f)
    [bf_result f; bf_n f; bf_text f; bf_meth f; bf_thread f].

Section Frame.
  Context `{!refinedcG Σ}.

  Definition bf_locals f : iProp Σ :=
    (bf_result f ↦|void*| ∗ bf_n f ↦|it_layout i64| ∗ bf_text f ↦|void*| ∗
      bf_meth f ↦|void*| ∗ bf_thread f ↦|void*| ∗ emp)%I.

  Definition bf_post f (Φ : val -> iProp Σ) v :=
    (va_space (bf_base f) ∗ bf_locals f ∗ Φ v)%I.

  Lemma wp_bv_frame env one api p args v raw names (Φ : val -> iProp Σ) :
    val_to_Z v u64 = Some raw ->
    fntbl_entry api (bv_body env one) -∗
    (∀ f, ⌜bf_layout f⌝ -∗ va_args (bf_base f) p args v names -∗ bf_locals f -∗
      WPs Goto "#0" {{ bf_blocks env one f, bf_post f Φ }}) -∗
    WP vector_public api p args v names {{ Φ }}.
  Proof.
    iIntros (Hv) "Hfn Hbody".
    iApply (wp_va_frame "func" (bv_body env one) _ _ _ _ _ _ _
      ltac:(by destruct one) ltac:(by destruct one) Hv with "Hfn").
    iIntros (frame ls Hl) "Hargs Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    have Hlocals : f_local_vars (bv_body env one) =
        [("result", void*); ("nargs", it_layout i64); ("funcstr", void*);
         ("meth", void*); ("tstate", void*)] by destruct one.
    rewrite Hlocals in Hlen. iEval (rewrite /va_locals Hlocals) in "Hlocals".
    destruct ls as [|res [|n [|text [|meth [|tls [|? ?]]]]]]; try discriminate.
    iDestruct "Hlocals" as "(Hr & Hn & Hs & Hm & Ht & _)".
    iDestruct (heap_mapsto_layout_has_layout with "Hr") as %Hr.
    iDestruct (heap_mapsto_layout_has_layout with "Hn") as %Hn.
    iDestruct (heap_mapsto_layout_has_layout with "Hs") as %Hs.
    iDestruct (heap_mapsto_layout_has_layout with "Hm") as %Hm.
    iDestruct (heap_mapsto_layout_has_layout with "Ht") as %Ht.
    set f := BuiltinVectorFrame frame res n text meth tls.
    destruct one; iApply ("Hbody" $! f with "[] Hargs [$Hr $Hn $Hs $Hm $Ht]");
      iPureIntro; split; [done|repeat split; done|done|repeat split; done].
  Qed.
End Frame.
