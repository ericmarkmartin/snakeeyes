From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Errors Raise ExceptionSetup.
From SnakeEyes.Iris Require Import Contract Raise.

Section Setup.
  Context {Σ : gFunctors} {W O E N H : Type}.
  Variable model : setup_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable string : N -> text -> iProp Σ.
  Variable optional_string : N -> option text -> iProp Σ.
  Variable live : H -> option O -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Local Notation result := (api_result O E).

  Definition inputs (p : N * H * H) (x : text * option O * option O) :=
    (string p.1.1 x.1.1 ∗ live p.1.2 x.1.2 ∗ live p.2 x.2)%I.

  Definition create_spec (entry : binding Σ (N * H * H) result) : iProp Σ :=
    (□ ∀ p x w, ⌜valid_dict model w x.2⌝ -∗ inputs p x -∗ runtime w None -∗
       run entry p (unary_post runtime inputs
         (λ y, new_exception model Plain y.1.1 y.1.2 y.2) p x w))%I.

  Definition doc_inputs (p : N * N * H * H) (x : text * option text * option O * option O) :=
    (string p.1.1.1 x.1.1.1 ∗ optional_string p.1.1.2 x.1.1.2 ∗
     live p.1.2 x.1.2 ∗ live p.2 x.2)%I.

  Definition document_spec (entry : binding Σ (N * N * H * H) result) : iProp Σ :=
    (□ ∀ p x w, ⌜valid_dict model w x.2⌝ -∗ doc_inputs p x -∗ runtime w None -∗
       run entry p (unary_post runtime doc_inputs
         (λ y, new_exception model (Documented y.1.1.2) y.1.1.1 y.1.2 y.2) p x w))%I.

  Definition arguments (p : H * H * H) (x : option O * option O * option O) :=
    (live p.1.1 x.1.1 ∗ live p.1.2 x.1.2 ∗ live p.2 x.2)%I.

  Definition import_spec (entry : binding Σ (H * H * H) unit) :=
    raise_spec runtime arguments arguments (λ x, set_import model x.1.1 x.1.2 x.2) entry.

  Definition subclass_args (p : H * H * H * H) (x : O * option O * option O * option O) :=
    (receiver p.1.1.1 x.1.1.1 ∗ arguments (p.1.1.2,p.1.2,p.2) (x.1.1.2,x.1.2,x.2))%I.

  Definition subclass_spec (entry : binding Σ (H * H * H * H) unit) :=
    raise_spec runtime subclass_args subclass_args
      (λ x, set_subclass model x.1.1.1 x.1.1.2 x.1.2 x.2) entry.

  (* When the default constructor succeeds, the client can use the
     result as an exception class in the post-call world. *)
  Let view := exceptions (errors (raising_model model)).
  Lemma run_default entry p full w :
    create_spec entry -∗ inputs p (full,None,None) -∗ runtime w None -∗
    run entry p (λ out, inputs p (full,None,None) ∗ ∃ after,
      ⌜new_exception model Plain full None None w out after⌝ ∗
      ⌜match out with
        | Returned cls => class_valid view after cls /\
            subclass view after cls (root_exception model) = true
        | Raised _ => True
        end⌝ ∗ runtime after (pending_error out))%I.
  Proof.
    iIntros "#Hentry Hp Hw".
    iApply (run_wand with "(Hentry [] Hp Hw)"); first done.
    iIntros (out) "H". iDestruct "H" as (after Hnew) "[$ Hw]".
    iExists after. iFrame. iSplit; first done. iPureIntro.
    destruct out as [cls|e]; last done.
    destruct (default_class _ _ _ _ _ _ Hnew) as [Hcls [Hsub _]]. auto.
  Qed.
End Setup.
