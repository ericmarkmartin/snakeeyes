From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Evaluation Interop.
From SnakeEyes.Iris Require Import Contract Effects Methods Argument OperatorPhase
  Reference Publication OptionalPublication Evaluation.
From SnakeEyes.Palladium Require Import EvaluationEntry EvaluationFrame EvaluationSetup
  EvaluationCode EvaluationLease EvaluationVector EvaluationExtended.

Section Extended.
  Context {Σ : gFunctors} {W A Id Frame Native : Type}.
  Variable engine : evaluator W A Id Id.
  Variable path : A -> activation_path Frame Id.
  Variable m : call_semantics W Id Id Frame Native.
  Variable runtime : W -> option Id -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable lease : Id -> A -> iProp Σ.
  Variable storage : Id -> vector_token Id -> iProp Σ.
  Local Notation state := (extended_context A Id).
  Local Notation reply := (api_result (option Id) Id).
  Local Notation returned := (success_refs (accepted_ref hold)).
  Local Notation ready := (prepared path m hold lease).
  Local Notation start := (binding Σ A (api_result Id Id)).
  Local Notation stop := (binding Σ (Id * A) unit).
  Local Notation release := (binding Σ state unit).
  Local Notation dispatch := (activation_spec engine path m runtime hold).
  Local Notation cleanup_fn := (finish_spec engine path runtime hold lease).

  (* Function and operand resources have different lifetimes. A call
     may change the runtime before the default and name tuples or the
     backing vector are released. *)
  Definition operand_resources (p : state) w :=
    (ready p.2.2 w ∗ storage p.1 p.2.1)%I.
  Definition operand_release_spec (drop : release) : iProp Σ :=
    (□ ∀ p w err, storage p.1 p.2.1 -∗ runtime w err -∗
      run drop p (λ _, ∃ u, ⌜release_operands engine p err w u⌝ ∗ runtime u err))%I.

  Definition present_entry (enter : start) (finish : stop) :=
    chain_binding (finish_binding enter finish) (pure_binding (@Some Id)).
  Definition operands_binding (enter : start) (finish : stop) (drop : release) :=
    cleanup_binding (reindex_binding (present_entry enter finish) (λ p, p.2.2)) drop.

  Lemma enter_with_operands enter finish drop p w :
    dispatch enter -∗ cleanup_fn finish -∗ operand_release_spec drop -∗
    operand_resources p w -∗ runtime w None -∗
    run_effect runtime (operands_binding enter finish drop) p (release_after_values engine p) w
      (λ r _, returned r).
  Proof.
    iIntros "#Henter #Hfinish #Hdrop [Hready Hstorage] Hw".
    iPoseProof (run_prepared engine path m runtime hold lease enter finish
      p.2.2 w with "Henter Hfinish Hready Hw") as "Hexec".
    iApply (run_cleanup runtime (reindex_binding (present_entry enter finish) (λ p, p.2.2))
      drop p (run_values engine p) (release_operands engine) w
      (λ r _, returned r) _ with "[Hexec]").
    - iApply (run_chain with "Hexec").
      + by iIntros (e t _) "$".
      + iIntros (x t _) "Hx Ht". iExists t. by iFrame.
    - iIntros (r t _) "Hr Ht".
      iApply (run_wand drop with "(Hdrop Hstorage Ht)").
      iIntros (_) "Hu". iDestruct "Hu" as (u Hrelease) "Hu". iExists u. by iFrame.
  Qed.

  Context {H V Handle : Type}.
  Variable input : H -> environment Id -> parameters Id -> iProp Σ.
  Variable maximum : Z.
  Local Notation setup := (binding Σ H (api_result (option state) Id)).

  Definition extended_setup_spec (load : setup) : iProp Σ :=
    (□ ∀ h env args w, ⌜valid engine w env args ∧ safe_counts maximum args⌝ -∗
      input h env args -∗ runtime w None -∗
      run_effect runtime load h (prepare_extended engine env args) w (λ r u,
        input h env args ∗
        match r with Returned (Some p) => operand_resources p u | _ => emp end))%I.

  Definition extended_binding (load : setup) enter finish drop :=
    chain_binding load (optional_binding (operands_binding enter finish drop)
      (pure_binding (λ _ : unit, @None Id))).

  Theorem run_extended load enter finish drop h env args w :
    valid engine w env args ∧ safe_counts maximum args ->
    extended_setup_spec load -∗ dispatch enter -∗ cleanup_fn finish -∗
    operand_release_spec drop -∗ input h env args -∗ runtime w None -∗
    run_effect runtime (extended_binding load enter finish drop) h
      (eval_extended engine env args) w (λ r _, input h env args ∗ returned r)%I.
  Proof.
    intros Hvalid. iIntros "#Hload #Henter #Hfinish #Hdrop Harg Hw".
    iPoseProof ("Hload" $! h env args w with "[//] Harg Hw") as "H".
    iApply (run_wand (extended_binding load enter finish drop) _
      (λ r, ∃ u, ⌜with_present (prepare_extended engine env args)
          (release_after_values engine) w r u⌝ ∗
        (input h env args ∗ returned r) ∗ runtime u (pending r))%I with "[H]").
    - iApply (run_chain with "H").
      + by iIntros (e t _) "[$ _]".
      + iIntros ([p|] t _) "[Harg Hp] Ht".
        * iApply (run_effect_frame runtime (operands_binding enter finish drop) with "Harg").
          by iApply (enter_with_operands with "Henter Hfinish Hdrop Hp Ht").
        * iExists t. by iFrame.
    - iIntros (r) "H". iDestruct "H" as (u Hstep) "[Hres Hu]".
      iExists u. iFrame. iPureIntro. by apply extended_setup.
  Qed.

  Variable denotes : V -> option Handle -> Prop.
  Variable owns : Handle -> Id -> iProp Σ.
  Variable publish : binding Σ reply V.

  (* The two absent cases may publish the same handle representation.
     Only an exception sets the pending indicator. *)
  Theorem implement_extended load enter finish drop :
    extended_setup_spec load -∗ dispatch enter -∗ cleanup_fn finish -∗
    operand_release_spec drop -∗ optional_publication_spec runtime hold denotes owns publish -∗
    extended_spec engine runtime input maximum (optional_owned denotes owns)
      (publish_binding (extended_binding load enter finish drop) publish).
  Proof.
    iIntros "#Hload #Henter #Hfinish #Hdrop #Hpub !>" (h env args w Hvalid) "Harg Hw".
    iPoseProof (run_extended _ _ _ _ _ _ _ _ Hvalid with
      "Hload Henter Hfinish Hdrop Harg Hw") as "H".
    iApply (run_wand (extended_binding load enter finish drop) with "H").
    iIntros (r) "Hr". iDestruct "Hr" as (u Hstep) "([Harg Hresult] & Hu)".
    iApply (run_wand publish with "(Hpub Hresult Hu)").
    iIntros (v) "[Href Hu]". iFrame "Harg". iExists r,u. destruct r; by iFrame.
  Qed.
End Extended.
