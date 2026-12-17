From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Evaluation Compilation ExpressionRun.
From SnakeEyes.Iris Require Import Contract Effects Argument GuardedUnary Loan ObjectCall
  Reference Temporary Evaluation Compilation CompileAt.

Section Defaults.
  Context {Σ : gFunctors} {W A O E H : Type}.
  Variable m : evaluator W A O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable optional : H -> option O -> iProp Σ.
  Variable null : H.
  Local Notation input := (eval_input receiver optional).
  Local Notation pair := (pair_resources receiver receiver).

  (* A constant absent-locals argument needs no independent object loan. *)
  Lemma at_defaults entry :
    (⊢ optional null None) ->
    eval_spec m runtime input entry -∗
    guarded_unary runtime pair (valid_defaults m) (λ x,eval_code m (defaults x))
      (reindex_binding entry (λ p : H * H,(p,null))).
  Proof.
    intros Hnull.
    iApply (GuardedUnary.project runtime input (λ w env,valid m w env empty) (eval_code m)
      entry (λ p : H * H,(p,null)) defaults pair).
    iIntros ([p q] [co g]) "[Hp Hq]". iSplitL "Hp Hq".
    - iFrame. iApply Hnull.
    - by iIntros "($ & $ & _)".
  Qed.
End Defaults.

Section Run.
  Context {Σ : gFunctors} {W O E H S V : Type}.
  Variable p : profile W O E.
  Variable valid : W -> O * O -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable bytes : S -> text -> iProp Σ.
  Variable receiver owns : H -> O -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable test : H -> iProp Σ.
  Local Notation owned := (owned_binding denotes owns).

  Definition post s q h a g w v :=
    (bytes s a.1 ∗ bytes q a.2 ∗ receiver h g ∗
      owned_post runtime denotes owns (execute p a g w) v)%I.

  (* Only the world produced by compilation must satisfy the evaluator
     precondition. In particular a failure never needs valid globals. *)
  Lemma run_expression compile eval drop s q h a g w :
    ready p valid a g w ->
    unary_spec runtime (pair_resources bytes bytes) (make p) (owned compile) -∗
    guarded_unary runtime (pair_resources receiver receiver) valid (evaluate p) (owned eval) -∗
    release_spec runtime denotes owns (release_code p) drop -∗ object_loan receiver owns test -∗
    bytes s a.1 -∗ bytes q a.2 -∗ receiver h g -∗ runtime w None -∗
    run compile (s,q) (λ v,
      (⌜denotes v None⌝ ∗ ∀ z,⌜denotes z None⌝ -∗ post s q h a g w z) ∨
      (∃ code,⌜denotes v (Some code)⌝ ∗ test code ∗
         run eval (code,h) (λ r,⌜∃ value,denotes r value⌝ ∗
           run drop v (λ _,post s q h a g w r))))%I.
  Proof.
    iIntros (Hready) "#Hcompile #Heval Hdrop Hloan Hs Hq Hg Hw".
    iPoseProof ("Hcompile" $! (s,q) a w with "[Hs Hq] Hw") as "H"; first by iFrame.
    iApply (run_temporary runtime receiver owns denotes test (release_code p) compile eval drop
      (λ code,(code,h)) (s,q) w (bytes s a.1 ∗ bytes q a.2 ∗ receiver h g)%I
      (make p a) (λ co,evaluate p (co,g)) (post s q h a g w)
      with "[H Hg] Hdrop Hloan [] []").
    - iApply (run_effect_wand with "H"). by iIntros (out t _) "[$ $]".
    - iIntros (code co mid Hc) "Hco (Hs & Hq & Hg) Hw".
      iPoseProof ("Heval" $! (code,h) (co,g) mid with "[] [Hco Hg] Hw") as "H".
      { iPureIntro. by apply Hready. }
      { by iFrame. }
      iApply (run_effect_wand with "H"). iIntros (out t _) "[Hco Hg]". by iFrame.
    - iIntros (r) "(Hs & Hq & Hg) Hr". by iFrame.
  Qed.
End Run.
