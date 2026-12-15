From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Modules ModuleDef ExtensionDef
  ModuleCreation ModuleExecution.
From SnakeEyes.Iris Require Import Contract Temporary ModuleExecution.
From SnakeEyes.CAPI Require Import Unary Binary Reference Binding ObjectCall
  Status Exception StatusCapture ModuleDef ExtensionDef ModuleCreation.

Definition exec_call api (a : loc * loc) := call_pair api a.1 a.2.

Section Execution.
  Context `{!refinedcG Σ} {W O Fn E : Type}.
  Variable m : execution W O loc Fn E.
  Variable env : profile Σ Fn.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Let cm := construction m.
  Let em := ext cm.
  Let decl := declaration env.
  Let release := release_value (module_ops em).

  Definition exec_api api :=
    exec_spec m runtime receiver decl (int_binding status_code (exec_call api)).

  Variable owned_error : loc -> E -> iProp Σ.

  Definition error_post p d x :=
    capture runtime owned_error (execute m d x)
      (λ _ _, receiver p x ∗ decl d (body em d))%I.

  Lemma wp_error_calls api take p d x w :
    admissible m w d x ->
    exec_api api -∗ get_raised_spec runtime owned_error take -∗
    receiver p x -∗ decl d (body em d) -∗ runtime w None -∗
    WP call_pair api p d {{ _, WP Call (Val take) [] {{ error_post p d x w }} }}.
  Proof.
    iIntros (Hadmit) "#Hapi Htake Hp Hd Hw".
    iPoseProof ("Hapi" $! p d x w with "[//] Hp Hd Hw") as "H".
    iApply (wp_capture runtime owned_error (execute m d x)
      (λ _ _, receiver p x ∗ decl d (body em d))%I status_code (exec_call api)
      (p,d) take w with "H Htake").
  Qed.

  Variable typ : loc.
  Let base := header (numbers em) typ.
  Let limit := max_int ssize_t.

  Definition loaded_result :=
    load_post m runtime receiver decl limit base owned pointer_value.

  Lemma preserve_header u v d :
    index (numbers em) u d = index (numbers em) v d -> base u d ⊢ base v d.
  Proof. intros H. by rewrite /base /header H. Qed.

  Lemma wp_load_calls make exec drop d p spec w :
    can_init (numbers em) limit d w -> safe_load m limit d spec w ->
    from_spec_api cm typ env runtime receiver owned make -∗ exec_api exec -∗
    decref_spec runtime owned release drop -∗ object_loan receiver owned wp_if_precond -∗
    base w d -∗ decl d (body em d) -∗ receiver p spec -∗ runtime w None -∗
    WP spec_call make (d,p,stable_version) {{ v,
      (⌜pointer_value v None⌝ ∗ ∀ z, ⌜pointer_value z None⌝ -∗ loaded_result d p spec w z) ∨
      (∃ h, ⌜pointer_value v (Some h)⌝ ∗ wp_if_precond h ∗
         WP call_pair exec h d {{ code, ∃ out : api_result unit E,
           ⌜val_to_Z code i32 = Some (encode_result status_code (-1) out).1⌝ ∗
           match out with
           | Returned _ => loaded_result d p spec w v
           | Raised _ => WP Call (Val drop) [Val v] {{ _,
               ∀ z, ⌜pointer_value z None⌝ -∗ loaded_result d p spec w z }}
           end }}) }}.
  Proof.
    iIntros (Hinit Hsafe) "Hmake Hex Hdrop Hloan Hbase Hdecl Hp Hw".
    iEval (rewrite decref_spec_equiv) in "Hdrop".
    iApply (run_load m runtime receiver decl limit base owned pointer_value wp_if_precond
      preserve_header version (projected_binding (spec_call make) id)
      (int_binding status_code (exec_call exec))
      (projected_binding (λ v, Call (Val drop) [Val v]) (λ _, tt))
      d p stable_version spec w stable_version_ok Hinit Hsafe
      with "Hmake Hex Hdrop Hloan Hbase Hdecl Hp Hw").
  Qed.
End Execution.
