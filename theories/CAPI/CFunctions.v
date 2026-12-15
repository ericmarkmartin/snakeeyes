From iris.base_logic.lib Require Import invariants.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects MethodDef CFunctions.
From SnakeEyes.Iris Require Import Contract CFunctions.
From SnakeEyes.CAPI Require Import Unary Binary Ternary Reference Binding ObjectCall MethodDef.

Definition creation_call kind api (arg : loc * loc * loc * loc) :=
  let '(d,p,q,r) := arg in
  match kind with
  | Basic => call_pair api d p
  | WithModule => call_three api d (val_of_loc p) q
  | WithClass => Call (Val api) [Val d; Val p; Val q; Val r]
  end.

Definition callback_call (fn : loc) (arg : val * loc) :=
  Call (Val fn) [Val arg.1; Val arg.2].

Section Binding.
  Context `{!refinedcG Σ} {W O Fn E : Type}.
  Variable m : function_model W O Fn E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable N : namespace.
  Variable address : Fn -> loc.
  Variable code : method_def Fn -> iProp Σ.

  Definition create_api kind api :=
    create_spec m runtime (method_entry N address code) (live_argument receiver)
      kind (object_binding owned (creation_call kind api)).

  Definition reference h f := live_argument receiver h (Some f).

  Definition flags_result (_ : W) (out : api_result Z E) (v : val) :=
    val_to_Z v i32 = Some (encode_result id (-1) out).1.

  Definition flags_api api :=
    get_spec m runtime reference flags flags_result (projected_binding (call_ptr api) id).

  Definition code_result (_ : W) (out : api_result Fn E) (v : val) :=
    pointer_value v (encode_result (λ fn, Some (address fn)) None out).1.

  Definition code_api api :=
    get_spec m runtime reference callback_code code_result (projected_binding (call_ptr api) id).

  Variable live : W -> O -> Prop.
  Variable pointer_of : W -> O -> loc.

  Definition self_result (w : W) (out : api_result (option O) E) (v : val) :=
    borrowed live pointer_of w (encode_result id None out).1 v.

  Definition self_api api :=
    get_spec m runtime reference exposed_self self_result (projected_binding (call_ptr api) id).

  Lemma wp_known_flags api h f w b :
    inspect m w f = Some b ->
    flags_api api -∗ reference h f -∗ runtime w None -∗
    WP call_ptr api h {{ v,
      ⌜val_to_Z v i32 = Some (flags b)⌝ ∗ reference h f ∗ runtime w None }}.
  Proof.
    intros Hknown. apply (run_known m runtime reference flags flags_result
      (projected_binding (call_ptr api) id) _ _ _ _ Hknown).
  Qed.

  Lemma wp_known_code api h f w b :
    inspect m w f = Some b ->
    code_api api -∗ reference h f -∗ runtime w None -∗
    WP call_ptr api h {{ v,
      ⌜v = val_of_loc (address (callback_code b))⌝ ∗ reference h f ∗ runtime w None }}.
  Proof.
    iIntros (Hknown) "Hapi Hf Hw".
    iPoseProof (run_known m runtime reference callback_code code_result
      (projected_binding (call_ptr api) id) _ _ _ _ Hknown with "Hapi Hf Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(%Hv & $ & $)".
    destruct Hv as [Hv Hnz]. iPureIntro. destruct (val_of_to_loc _ _ Hv) as [Heq|[_ Heq]].
    - exact Heq.
    - by rewrite Heq in Hnz.
  Qed.

  Lemma wp_known_self api h f w b :
    inspect m w f = Some b ->
    self_api api -∗ reference h f -∗ runtime w None -∗
    WP call_ptr api h {{ v, ⌜borrowed live pointer_of w (exposed_self b) v⌝ ∗
                             reference h f ∗ runtime w None }}.
  Proof.
    intros Hknown. apply (run_known m runtime reference exposed_self self_result
      (projected_binding (call_ptr api) id) _ _ _ _ Hknown).
  Qed.

  Variable invoke : option O -> O -> effect W O E.

  Definition callback_api fn :=
    one_arg_spec runtime reference (borrowed live pointer_of) invoke
      (object_binding owned (callback_call fn)).

  Lemma wp_invoke fn s p self x w :
    borrowed live pointer_of w self s ->
    callback_api fn -∗ reference p x -∗ runtime w None -∗
    WP callback_call fn (s,p) {{ v, reference p x ∗ object_post runtime owned (invoke self x w) v }}.
  Proof.
    iIntros (Hborrow) "#Hapi Hx Hw".
    iPoseProof ("Hapi" $! s p self x w with "[//] Hx Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (out) "[Howned H]". iDestruct "H" as (after Hcall) "[$ Hw]".
    iExists out, after. iSplit; first done. destruct out; by iFrame.
  Qed.
End Binding.
