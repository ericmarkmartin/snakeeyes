From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import FrameScopes Evaluation Compilation ImportExecution ModulePublish.
From SnakeEyes.Iris Require Import Contract Loan ImportExecution CompileAt PublishBinding.
From SnakeEyes.CAPI Require Import Binary CString Reference Binding ObjectCall WithTemporary
  AsciiConversion Compilation ImportExecution ByteBinding.

Definition request (api : loc) (a : (loc * Qp) * (loc * Qp)) :=
  call_compile api (a.1,a.2,i2v 257 i32).

Section Publish.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable p : profile W O E.
  Variable valid : W -> O -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.

  Definition make_api api :=
    unary_spec runtime (pair_resources name name) (ModulePublish.make p)
      (object_binding owned (request api)).

  Definition post h q source key w v :=
    (name h source ∗ name q key ∗
       object_post runtime owned (ModulePublish.publish p (source,key) w) v)%I.

  Lemma wp_start make invoke drop h q source key w :
    ready p valid ->
    make_api make -∗ compact (module_ops p) valid runtime receiver owned NoPaths invoke -∗
    decref_spec runtime owned (release_code p) drop -∗ loan receiver owned -∗
    name h source -∗ name q key -∗ runtime w None -∗
    WP request make (h,q) {{ temporary_steps (call_pair invoke q.1) drop (post h q source key w) }}.
  Proof.
    iIntros (Hready) "Hmake Hinvoke Hdrop Hloan Hs Hn Hw".
    iEval (rewrite decref_spec_equiv) in "Hdrop".
    iApply (PublishBinding.run_publish p valid runtime receiver owned name optional_cstring_fraction
      pointer_value wp_if_precond (projected_binding (request make) id)
      (projected_binding (bytes_call NoPaths invoke) id)
      (projected_binding (λ v,Call (Val drop) [Val v]) (λ _,tt))
      h q (NULL_loc,1%Qp) source key w (post h q source key w) Hready
      with "Hmake Hinvoke Hdrop Hloan [] [] Hs Hn Hw []"); [done|done|].
    iIntros (v) "$ $ Hr". by rewrite object_post_equiv.
  Qed.
End Publish.

Section Projection.
  Context `{!refinedcG Σ}.
  Context {W A O P E T : Type}.
  Variable m : execution_model W A O P E.
  Variable cm : compiler W A O E T.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.

  Lemma make_projection api :
    compile_api cm runtime owned api -∗ make_api (project m cm) runtime owned api.
  Proof.
    have Hflag : mode (i2v 257 i32) (Some ModuleInput) by exists 257.
    exact (CompileAt.select cm runtime name mode (object_binding owned (call_compile api))
      _ _ Hflag).
  Qed.

  Lemma post_equiv h q source key w v :
    post (project m cm) runtime owned h q source key w v ⊣⊢
    published_post m runtime owned cm h q source key w v.
  Proof.
    iSplit; iIntros "($ & $ & H)"; iDestruct "H" as (r t Hstep) "H";
      iExists r,t; iFrame; iPureIntro; by apply publish_exact.
  Qed.
End Projection.
