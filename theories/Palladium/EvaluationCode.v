From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects FrameScopes Evaluation Interop.
From SnakeEyes.Iris Require Import Contract Effects Methods Argument Interop
  Publication ObjectCall Evaluation.
From SnakeEyes.Palladium Require Import EvaluationEntry EvaluationFrame EvaluationSetup.

Section Code.
  Context {Σ : gFunctors} {W A Id Frame Native : Type}.
  Variable engine : evaluator W A Id Id.
  Variable path : A -> activation_path Frame Id.
  Variable m : call_semantics W Id Id Frame Native.
  Variable runtime : W -> option Id -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable lease : Id -> A -> iProp Σ.
  Local Notation result := (api_result Id Id).
  Local Notation pair := (Id * A)%type.
  Local Notation start := (binding Σ A result).
  Local Notation stop := (binding Σ pair unit).
  Local Notation active := (active_loans path hold).
  Local Notation drop := (FrameScopes.release (frames engine)).

  (* The activation has independent input loans. The remaining lease
     records what the caller still owns about the temporary function. *)
  Definition prepared (p : pair) w :=
    (⌜activation_selected path m p.2 w⌝ ∗ active p.2 ∗ lease p.1 p.2)%I.
  Definition finish_spec (finish : stop) : iProp Σ :=
    (□ ∀ p w err, active p.2 -∗ lease p.1 p.2 -∗ runtime w err -∗
      run finish p (λ _, ∃ u, ⌜drop p.1 err w u⌝ ∗ runtime u err))%I.
  Definition finish_binding (enter : start) (finish : stop) :=
    cleanup_binding (reindex_binding enter snd) finish.

  (* Release occurs after execution. It can change the world and
     reenter, but the returned root and the pending error survive. *)
  Lemma run_prepared enter finish p w :
    activation_spec engine path m runtime hold enter -∗ finish_spec finish -∗
    prepared p w -∗ runtime w None -∗
    run_effect runtime (finish_binding enter finish) p (finish_invoke engine p)
      w (λ r _, success_refs hold r).
  Proof.
    iIntros "#Henter #Hfinish (%Hselect & Hactive & Hlease) Hw".
    iApply (run_cleanup runtime (reindex_binding enter snd) finish p
      (eval_frame engine p.2) (λ pair, drop pair.1) w
      (λ r _, active p.2 ∗ success_refs hold r)%I _ with "(Henter [//] Hactive Hw)").
    iIntros (r u _) "[Hactive Hr] Hu".
    iApply (run_wand finish with "(Hfinish Hactive Hlease Hu)").
    iIntros (_) "H". iDestruct "H" as (t Hdrop) "Ht". iExists t. by iFrame.
  Qed.

  Context {H V Handle : Type}.
  Variable input : H -> environment Id -> iProp Σ.
  Local Notation setup := (binding Σ H (api_result pair Id)).

  Definition setup_spec (load : setup) : iProp Σ :=
    (□ ∀ h env w, ⌜valid engine w env empty⌝ -∗ input h env -∗ runtime w None -∗
      run_effect runtime load h (prepare_code engine env) w (λ out u,
        input h env ∗ match out with Returned p => prepared p u | Raised _ => emp end))%I.

  Definition evaluation_binding (load : setup) (enter : start) (finish : stop) :=
    chain_binding load (finish_binding enter finish).

  Theorem run_evaluation load enter finish h env w :
    valid engine w env empty ->
    setup_spec load -∗ activation_spec engine path m runtime hold enter -∗ finish_spec finish -∗
    input h env -∗ runtime w None -∗
    run_effect runtime (evaluation_binding load enter finish) h (eval_code engine env)
      w (λ r _, input h env ∗ success_refs hold r)%I.
  Proof.
    intros Hvalid. iIntros "#Hload #Henter #Hfinish Hinputs Hw".
    iPoseProof ("Hload" $! h env w with "[//] Hinputs Hw") as "H".
    iApply (run_wand (evaluation_binding load enter finish) _
      (λ r, ∃ u, ⌜chain (prepare_code engine env) (finish_invoke engine) w r u⌝ ∗
        (input h env ∗ success_refs hold r) ∗ runtime u (pending r))%I with "[H]").
    - iApply (run_chain with "H").
      + by iIntros (e t _) "[$ _]".
      + iIntros (p t _) "[Hinputs Hp] Ht".
        iApply (run_effect_frame with "Hinputs").
        by iApply (run_prepared with "Henter Hfinish Hp Ht").
    - iIntros (r) "H". iDestruct "H" as (u Hchain) "[Hrefs Hu]".
      iExists u. iFrame. iPureIntro. by apply eval_code_prepared.
  Qed.

  Variable denotes : V -> option Handle -> Prop.
  Variable owns : Handle -> Id -> iProp Σ.
  Variable publish : binding Σ result V.

  Theorem implement_evaluation load enter finish :
    setup_spec load -∗ activation_spec engine path m runtime hold enter -∗ finish_spec finish -∗
    publication_spec runtime hold denotes owns publish -∗
    eval_spec engine runtime input (owned_binding denotes owns
      (publish_binding (evaluation_binding load enter finish) publish)).
  Proof.
    iIntros "#Hload #Henter #Hfinish #Hpub !>" (h env w Hvalid) "Hinputs Hw".
    iApply (publish_run runtime hold denotes owns (evaluation_binding load enter finish)
      publish h (eval_code engine env) w (λ _ _, input h env) with "Hpub").
    by iApply (run_evaluation _ _ _ _ _ _ Hvalid with "Hload Henter Hfinish Hinputs Hw").
  Qed.
End Code.
