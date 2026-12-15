From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text FrameScopes Evaluation Compilation.
From SnakeEyes.Iris Require Import Contract Effects Reference ObjectCall Temporary Evaluation.

Section Compilation.
  Context {Σ : gFunctors} {W A O E T S M H V : Type}.
  Variable m : compiler W A O E T.
  Let ev := evaluator_model m.
  Variable runtime : W -> option E -> iProp Σ.
  Variable bytes : S -> text -> iProp Σ.
  Variable mode : M -> option start -> Prop.
  Local Notation result := (api_result O E).

  Definition compile_spec (entry : binding Σ (S * S * M) result) : iProp Σ :=
    (□ ∀ p q v source filename kind w, ⌜mode v kind⌝ -∗
      bytes p source -∗ bytes q filename -∗ runtime w None -∗
      run_effect runtime entry (p,q,v) (compile m source filename kind) w
        (λ _ _, bytes p source ∗ bytes q filename))%I.

  Lemma run_invalid_start entry p q v source filename kind w :
    mode v kind -> (kind = None \/ kind = Some Signature) ->
    compile_spec entry -∗ bytes p source -∗ bytes q filename -∗ runtime w None -∗
    run entry (p,q,v) (λ out, bytes p source ∗ bytes q filename ∗
      ∃ e after, ⌜out = Raised e⌝ ∗ runtime after (Some e))%I.
  Proof.
    iIntros (Hv Hkind) "#Hapi Hp Hq Hw".
    iPoseProof ("Hapi" $! p q v source filename kind w with "[//] Hp Hq Hw") as "H".
    iApply (run_wand with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hrun) "[[$ $] Hw]".
    destruct (invalid _ _ _ _ _ _ _ Hkind Hrun) as [e ->]. iExists e, after. by iFrame.
  Qed.

  Variable receiver owns : H -> O -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable test : H -> iProp Σ.
  Variable optional : H -> option O -> iProp Σ.

  Definition borrow_code := object_loan receiver owns test.

  Definition eval_input (arg : H * H * H) (env : environment O) : iProp Σ :=
    (receiver arg.1.1 (compiled env) ∗ receiver arg.1.2 (global_dict env) ∗
      optional arg.2 (local_map env))%I.

  Definition executed p q h source filename g w v : iProp Σ :=
    (bytes p source ∗ bytes q filename ∗ receiver h g ∗
      owned_post runtime denotes owns (execute m source filename g w) v)%I.

  Definition compiled_result p q source filename kind w (R : iProp Σ)
      (action : O -> effect W O E) v : iProp Σ :=
    (bytes p source ∗ bytes q filename ∗ R ∗
      owned_post runtime denotes owns
        (chain (compile m source filename kind)
          (λ co, cleanup (release (frames ev)) co (action co)) w) v)%I.

  (* The continuation may reuse either string after successful compilation.
     Release the temporary code on both exits, preserving the indicator. *)
  Lemma run_compiled {Arg : Type} make (invoke : binding Σ Arg V) drop
      (arg : H -> Arg) p q flag source filename kind w R action :
    mode flag kind ->
    compile_spec (owned_binding denotes owns make) -∗
    release_spec runtime denotes owns (release (frames ev)) drop -∗ borrow_code -∗
    bytes p source -∗ bytes q filename -∗ R -∗ runtime w None -∗
    (∀ code co mid, ⌜compile m source filename kind w (Returned co) mid⌝ -∗
      receiver code co -∗ bytes p source -∗ bytes q filename -∗ R -∗ runtime mid None -∗
      run_effect runtime (owned_binding denotes owns invoke) (arg code) (action co) mid
        (λ _ _, receiver code co ∗ bytes p source ∗ bytes q filename ∗ R)) -∗
    run make (p,q,flag) (λ v,
      (⌜denotes v None⌝ ∗ ∀ z, ⌜denotes z None⌝ -∗
         compiled_result p q source filename kind w R action z) ∨
      (∃ code, ⌜denotes v (Some code)⌝ ∗ test code ∗
         run invoke (arg code) (λ r, ⌜∃ value, denotes r value⌝ ∗
           run drop v (λ _, compiled_result p q source filename kind w R action r))))%I.
  Proof.
    iIntros (Hflag) "#Hmake #Hdrop #Hborrow Hp Hq HR Hw Huse".
    iPoseProof ("Hmake" $! p q flag source filename kind w with "[//] Hp Hq Hw") as "H".
    iApply (run_temporary runtime receiver owns denotes test (release (frames ev))
      make invoke drop arg (p,q,flag) w (bytes p source ∗ bytes q filename ∗ R)%I
      (compile m source filename kind) action (compiled_result p q source filename kind w R action)
      with "[H HR] Hdrop Hborrow [Huse] []").
    - iApply (run_effect_wand with "H"). iIntros (out after _) "[$ $]". done.
    - iIntros (code co mid Hrun) "Hco (Hp & Hq & HR) Hw".
      iApply ("Huse" with "[//] Hco Hp Hq HR Hw").
    - iIntros (r) "(Hp & Hq & HR) Hpost". by iFrame.
  Qed.

  (* The temporary code stays alive through evaluation. Release it on
     either exit and keep any pending exception from evaluation intact. *)
  Lemma run_expression make evaluate drop p q h flag null source filename g w :
    mode flag (Some Expression) -> globals_ready m source filename g w ->
    compile_spec (owned_binding denotes owns make) -∗
    eval_spec ev runtime eval_input (owned_binding denotes owns evaluate) -∗
    release_spec runtime denotes owns (release (frames ev)) drop -∗
    borrow_code -∗ optional null None -∗
    bytes p source -∗ bytes q filename -∗ receiver h g -∗ runtime w None -∗
    run make (p,q,flag) (λ v,
      (⌜denotes v None⌝ ∗ ∀ z, ⌜denotes z None⌝ -∗ executed p q h source filename g w z) ∨
      (∃ code, ⌜denotes v (Some code)⌝ ∗ test code ∗
         run evaluate (code,h,null) (λ r, ⌜∃ value, denotes r value⌝ ∗
           run drop v (λ _, executed p q h source filename g w r))))%I.
  Proof.
    iIntros (Hflag Hglobals) "Hmake #Heval Hdrop Hborrow Hnull Hp Hq Hg Hw".
    iApply (run_compiled make evaluate drop (λ code, (code,h,null)) p q flag
      source filename (Some Expression) w (receiver h g)
      (λ co, eval_code ev (Env co g None)) Hflag with "Hmake Hdrop Hborrow Hp Hq Hg Hw").
    iIntros (code co mid Hrun) "Hco Hp Hq Hg Hw".
    have Hvld := ready_to_evaluate _ _ _ _ _ _ _ Hglobals Hrun.
    iPoseProof ("Heval" $! (code,h,null) (Env co g None) mid
      with "[] [Hco Hg Hnull] Hw") as "H"; [done|by iFrame|].
    iApply (run_wand (owned_binding denotes owns evaluate) with "H").
    iIntros (out) "H". iDestruct "H" as (after Hstep) "[(Hco & Hg & _) Hw]".
    iExists after. by iFrame.
  Qed.
End Compilation.
