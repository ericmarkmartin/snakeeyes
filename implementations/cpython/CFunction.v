From iris.base_logic.lib Require Import invariants.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects MethodDef CFunctions.
From SnakeEyes.Iris Require Import Contract CFunctions.
From SnakeEyes.CAPI Require Import Unary Binding Reference Errors CString MethodDef CFunctions.
From SnakeEyes.CPython Require Import BufferRequest CFunctionCheck CFunctionView.

Local Open Scope string_scope.

Section Getters.
  Context `{!refinedcG Σ} {W O Fn E : Type}.
  Variable m : function_model W O Fn E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable N : namespace.
  Variable address : Fn -> loc.
  Variable code : method_def Fn -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable pointer_of : W -> O -> loc.

  Local Notation ref := (reference receiver).

  Definition bad_function k env : iProp Σ :=
    (□ ∀ h f w, ⌜inspect m w f = None⌝ -∗ ref h f -∗ runtime w None -∗
       cstring (getter_file env) (abstract_bytes "Objects/methodobject.c") ∗
       (cstring (getter_file env) (abstract_bytes "Objects/methodobject.c") -∗
        WP getter_failure k env {{ _, ref h f ∗ raised_post runtime (wrong_type m f w) }}))%I.

  Definition getter_dependencies k env helper : iProp Σ :=
    (check_code env ∗ fntbl_entry helper (getter_inline k) ∗
     inspect_access N address code live pointer_of m runtime receiver env ∗
     bad_function k env)%I.

  Lemma wp_getter_api {A : Type} k env api helper (project : builtin O Fn -> A)
      (represents : W -> api_result A E -> val -> Prop) :
    (∀ w b v, getter_value address live pointer_of k w b v ->
      represents w (Returned (project b)) v) ->
    (∀ after e, represents after (Raised e) (getter_sentinel k)) ->
    fntbl_entry api (getter_body k env helper) -∗ getter_dependencies k env helper -∗
    get_spec m runtime ref project represents (projected_binding (call_ptr api) id).
  Proof.
    iIntros (Hgood Hbad) "#Hapi (#Hcheck & #Hhelper & #Haccess & #Herror) !>".
    iIntros (h f w) "Hf Hw".
    iDestruct ("Haccess" with "Hf Hw") as "[Hview Hclose]".
    destruct (inspect m w f) as [b|] eqn:Hinspect.
    - iPoseProof (wp_known_builtin with "Hapi Hcheck Hhelper Hview") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (v) "[%Hv Hview]".
      iExists (Returned (project b)), w.
      iSplit; last by iApply "Hclose".
      iPureIntro. split; last by apply Hgood. by rewrite /get Hinspect /succeed.
    - iApply (wp_checked_getter with "Hapi Hcheck Hview"). iIntros "Hview".
      iDestruct ("Hclose" with "Hview") as "[Hf Hw]".
      iDestruct ("Herror" $! h f w with "[//] Hf Hw") as "[Hfile Hcall]".
      iApply (wp_wand with "(Hcall Hfile)"). iIntros (v) "[Hf Herrpost]".
      iDestruct "Herrpost" as (e after Herr) "Hw".
      iExists (Raised e), after. iFrame "Hf Hw". iPureIntro. split; last by apply Hbad.
      rewrite /get Hinspect. by exists e.
  Qed.

  Theorem wp_PyCFunction_GetFunction env api helper :
    fntbl_entry api (getter_body GetCode env helper) -∗
    getter_dependencies GetCode env helper -∗ code_api m runtime receiver address api.
  Proof.
    apply (wp_getter_api GetCode).
    - intros w b v [-> Hnz]. split; [apply val_to_of_loc|done].
    - intros after e. apply val_to_of_loc.
  Qed.

  Theorem wp_PyCFunction_GetSelf env api helper :
    fntbl_entry api (getter_body GetSelf env helper) -∗
    getter_dependencies GetSelf env helper -∗ self_api m runtime receiver live pointer_of api.
  Proof.
    apply (wp_getter_api GetSelf).
    - by intros w b v Hv.
    - intros after e. apply val_to_of_loc.
  Qed.

  Theorem wp_PyCFunction_GetFlags env api helper :
    fntbl_entry api (getter_body GetFlags env helper) -∗
    getter_dependencies GetFlags env helper -∗ flags_api m runtime receiver api.
  Proof.
    apply (wp_getter_api GetFlags).
    - by intros w b v Hv.
    - done.
  Qed.
End Getters.
