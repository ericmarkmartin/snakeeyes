From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text FrameScopes Evaluation Compilation ImportExecution.
From SnakeEyes.Iris Require Import Contract Effects Reference ObjectCall Compilation.

Inductive paths := NoPaths | SourcePath | BothPaths.

Definition allows (form : paths) (source cached : option text) :=
  match form with
  | NoPaths => source = None /\ cached = None
  | SourcePath => cached = None
  | BothPaths => True
  end.

Section Execution.
  Context {Σ : gFunctors} {W A O P E H V S M T : Type}.
  Variable m : execution_model W A O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable optional : H -> option O -> iProp Σ.
  Variable bytes : S -> text -> iProp Σ.
  Variable path : S -> option text -> iProp Σ.
  Local Notation result := (api_result O E).

  Definition object_spec (entry : binding Σ (H * H * H * H) result) : iProp Σ :=
    (□ ∀ n h p c name co source cached w, ⌜suitable m w co⌝ -∗
      receiver n name -∗ receiver h co -∗ optional p source -∗ optional c cached -∗
      runtime w None -∗
      run_effect runtime entry (n,h,p,c) (exec_object m name co source cached) w
        (λ _ _, receiver n name ∗ receiver h co ∗ optional p source ∗ optional c cached))%I.

  Definition bytes_spec form (entry : binding Σ (S * H * S * S) result) : iProp Σ :=
    (□ ∀ n h p c name co source cached w, ⌜suitable m w co ∧ allows form source cached⌝ -∗
      bytes n name -∗ receiver h co -∗ path p source -∗ path c cached -∗
      runtime w None -∗
      run_effect runtime entry (n,h,p,c) (exec_bytes m name co source cached) w
        (λ _ _, bytes n name ∗ receiver h co ∗ path p source ∗ path c cached))%I.

  Variable cm : compiler W A O E T.
  Variable mode : M -> option start -> Prop.
  Variable owns : H -> O -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable test : H -> iProp Σ.

  Definition published p q source name w :=
    compiled_result cm runtime bytes owns denotes p q source name (Some ModuleInput) w emp%I
      (λ co, exec_bytes m name co None None).

  (* The filename supplied to the compiler is reused as the module name.
     Its interpretation as a filesystem path and as UTF-8 can differ. *)
  Lemma run_publish make invoke drop p q flag null source name w :
    evaluator_model cm = engine m -> mode flag (Some ModuleInput) ->
    compile_spec cm runtime bytes mode (owned_binding denotes owns make) -∗
    bytes_spec NoPaths (owned_binding denotes owns invoke) -∗
    release_spec runtime denotes owns (release (frames (evaluator_model cm))) drop -∗
    borrow_code receiver owns test -∗ path null None -∗ path null None -∗
    bytes p source -∗ bytes q name -∗ runtime w None -∗
    run make (p,q,flag) (λ v,
      (⌜denotes v None⌝ ∗ ∀ z, ⌜denotes z None⌝ -∗ published p q source name w z) ∨
      (∃ code, ⌜denotes v (Some code)⌝ ∗ test code ∗
         run invoke (q,code,null,null) (λ r, ⌜∃ value, denotes r value⌝ ∗
           run drop v (λ _, published p q source name w r))))%I.
  Proof.
    iIntros (Hengine Hflag) "Hmake #Hinvoke Hdrop Hloan Hpath Hcache Hp Hq Hw".
    iApply (run_compiled cm runtime bytes mode receiver owns denotes test make invoke drop
      (λ code, (q,code,null,null)) p q flag source name (Some ModuleInput) w emp%I
      (λ co, exec_bytes m name co None None) Hflag with "Hmake Hdrop Hloan Hp Hq [] Hw");
      first done.
    iIntros (code co mid Hcompile) "Hco Hp Hq _ Hw".
    have Hready := compiled_ready m cm source name w co mid Hengine Hcompile.
    iPoseProof ("Hinvoke" $! q code null null name co None None mid
      with "[] Hq Hco Hpath Hcache Hw") as "H"; first by iPureIntro; repeat split; done.
    iApply (run_wand (owned_binding denotes owns invoke) with "H").
    iIntros (out) "H". iDestruct "H" as (after Hstep) "[(Hq & Hco & _) Hw]".
    iExists after. by iFrame.
  Qed.
End Execution.
