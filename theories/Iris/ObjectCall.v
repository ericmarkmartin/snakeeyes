From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.Iris Require Import Contract Reference.

Section ObjectCall.
  Context {Σ : gFunctors} {Arg V H O E : Type}.
  Variable denotes : V -> option H -> Prop.
  Variable owns : H -> O -> iProp Σ.
  Local Notation result := (api_result O E).

  Definition result_reference (out : result) v : iProp Σ :=
    optional_owned denotes owns (match out with Returned o => Some o | Raised _ => None end) v.

  (* Expose an object result at the logical level. At the underlying
     entry point, success must also hand out a fresh ownership obligation
     for the returned handle. Failure hands out only the absent value. *)
  Definition owned_binding (entry : binding Σ Arg V) : binding Σ Arg result.
  Proof.
    refine {| run := λ p Φ, run entry p (λ v, ∃ out, result_reference out v ∗ Φ out)%I |}.
    iIntros (p Φ Ψ) "Hcall Hk". iApply (run_wand with "Hcall").
    iIntros (v) "Hv". iDestruct "Hv" as (out) "[Href Hout]".
    iExists out. iFrame. iApply ("Hk" with "Hout").
  Defined.

  Context {W X : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable argument : Arg -> X -> iProp Σ.
  Variable action : X -> W -> result -> W -> Prop.

  Lemma result_reference_equiv out after v :
    result_reference out v ∗ runtime after (pending_error out) ⊣⊢
    owned_result runtime denotes owns out after v.
  Proof. by destruct out. Qed.

  (* The input and returned object types may differ. In particular an
     optional input can return an ordinary object. *)
  Lemma owned_call_equiv entry :
    unary_spec runtime argument action (owned_binding entry) ⊣⊢
    (□ ∀ p x w, argument p x -∗ runtime w None -∗
      run entry p (λ v, argument p x ∗ owned_post runtime denotes owns (action x w) v))%I.
  Proof.
    iSplit; iIntros "#Hspec !>" (p x w) "Hp Hw";
      iPoseProof ("Hspec" with "Hp Hw") as "Hcall";
      iApply (run_wand entry with "Hcall"); iIntros (v) "Hv".
    - iDestruct "Hv" as (out) "[Href Hpost]".
      iDestruct "Hpost" as (after Hout) "[$ Hw]".
      iExists out, after. rewrite -result_reference_equiv. by iFrame.
    - iDestruct "Hv" as "[Hp Hpost]".
      iDestruct "Hpost" as (out after Hout) "Hresult".
      iEval (rewrite -result_reference_equiv) in "Hresult".
      iDestruct "Hresult" as "[Href Hw]". iExists out. iFrame "Href".
      iExists after. by iFrame.
  Qed.
End ObjectCall.
