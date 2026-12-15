From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Protocol Iteration.
From SnakeEyes.CAPI Require Import Unary Iteration.
From SnakeEyes.CPython Require Import Fields SizeDispatch TruthOps NextCode NextError NextResult.

Local Open Scope string_scope.

Section Next.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable capabilities : W -> O -> capability -> bool.
  Variable slot : W -> O -> addr.
  Variable advance : O -> W -> api_result (option O) E -> W -> Prop.
  Variable exception_type : W -> E -> loc.
  Variable is_stop : E -> bool.
  Variable release_stop : E -> W -> W -> Prop.

  Definition next_fields : iProp Σ :=
    (□ ∀ p x w, ⌜supports CheckIterator (capabilities w x) = true⌝ -∗
      receiver p x -∗ runtime w None -∗
      ∃ t, let field := ptr_field t struct__typeobject "tp_iternext" (fn_loc (slot w x)) in
        object_type p t ∗ field ∗ (object_type p t -∗ field -∗ receiver p x ∗ runtime w None))%I.

  (* Return both header fields before invoking the iterator. The callback
     can change the world, return an item, signal exhaustion or raise. *)
  Definition next_callback : iProp Σ :=
    (□ ∀ p x w, ⌜supports CheckIterator (capabilities w x) = true⌝ -∗
      receiver p x -∗ runtime w None -∗
      WP call_ptr (fn_loc (slot w x)) p {{ v, receiver p x ∗ ∃ out after,
        ⌜advance x w out after⌝ ∗ next_value runtime owned out after v }})%I.

  Lemma wp_PyIter_Next env api :
    fntbl_entry api (next_body env) -∗ fntbl_entry (next_type env) impl_Py_TYPE -∗
    next_fields -∗ next_callback -∗
    next_errors runtime exception_type is_stop release_stop env -∗
    next_spec runtime receiver owned capabilities advance is_stop release_stop api.
  Proof.
    iIntros "#Hfn #Htype #Hfields #Hslot #Herrors !>" (p x w Hiter) "Hp Hw".
    iApply (wp_next_frame env with "Hfn").
    iIntros (a result tmp Ha) "Ha Hr Htmp". next_jump.
    iDestruct ("Hfields" with "[] Hp Hw") as (t) "(Hobj & Hfield & Hclose)"; first done.
    iPoseProof (read_type_member "tp_iternext" (next_type env) a p t (fn_loc (slot w x))
      ltac:(by eexists) Ha with "Htype") as "#Hread".
    wps_bind. iApply wp_call_bind.
    iApply ("Hread" with "[$Ha $Hobj $Hfield]"). iIntros "((Ha & Hobj) & Hfield)".
    iDestruct ("Hclose" with "Hobj Hfield") as "[Hp Hw]". simpl.
    iPoseProof (read_local a p Ha) as "#Hlocal". iApply ("Hlocal" with "Ha"). iIntros "Ha".
    iPoseProof ("Hslot" $! p x w with "[] Hp Hw") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (v) "[Hp Hpost]".
    iDestruct "Hpost" as (out after Hadvance) "Hvalue".
    iApply (wps_next_result _ _ _ _ _ _ _ env a result tmp p x w v out after Hadvance
      with "Herrors [Ha] Hr Htmp Hp Hvalue").
    by iApply (forget_pointer with "Ha").
  Qed.
End Next.
