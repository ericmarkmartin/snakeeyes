From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects FrameScopes Evaluation VectorArguments.
From SnakeEyes.Iris Require Import Contract Effects Argument Ownership RootList GraphRoots
  GraphHandles Reference Size Interop Publication OptionalPublication Evaluation Realization.
From SnakeEyes.Palladium Require Import Language Binding StackWP SavedGlobalModel
  RelayBinding RelayTyping RelaySafety ParameterPlan EvaluationEntry EvaluationFrame
  EvaluationCode EvaluationVector EvaluationExtended EvaluationOperands ThunkEvaluation
  OuterEvaluation OuterEvaluationTrace.

Definition evaluation_update {Σ A B} (value : A -> B) : binding Σ A B.
Proof.
  refine {| run := λ h Φ, (|==> Φ (value h))%I |}.
  iIntros (h Φ Ψ) "H Hk". iMod "H". iModIntro. by iApply "Hk".
Defined.

Lemma realize_evaluation_update {Σ A B} (value : A -> B) :
  realizable (evaluation_update (Σ:=Σ) value).
Proof. iIntros (h Φ) "H". iMod "H". iModIntro. by iExists _. Qed.

Definition operand_ids named :=
  vector_keys (arguments (extended_inputs named)) ++ parameter_values (extended_inputs named).
Definition storage_ids defs (token : vector_token nat) :=
  match token with None => [defs] | Some (n,_) => [n;defs] end.

Lemma operands_live named w :
  Forall (live (binding_heap w)) (11 :: operand_ids named).
Proof.
  constructor; first by exists (global_namespace w).
  destruct named.
  - constructor; first by exists (global_plain []).
    constructor; first by exists (global_plain [4;11]).
    constructor; [by exists (global_plain [])|done].
  - constructor; [by exists (global_plain [])|done].
Qed.

Lemma setup_storage_live named w :
  Forall (live (binding_heap w)) (storage_ids 16 (supplied_storage named)).
Proof.
  destruct (evaluation_tuples w) as [(d & Hd & _) (n & Hn & _)].
  destruct named; [constructor; first by exists n|]; (constructor; [by exists d|done]).
Qed.

Lemma setup_function_live named w :
  Forall (live (binding_heap w)) (10 :: supplied_values named).
Proof.
  constructor; first by exists (global_plain [9;11]).
  destruct named; constructor; try done; [by exists (global_plain [4;11])|by exists (global_plain [])].
Qed.

Section Bindings.
  Context `{!objectsG Σ nat, !invGS Σ, !ghost_varG Σ (machine_state binding_state nat)}.
  Variable sc : thunk_scopes.
  Variable space : bool.
  Variable γ : object_names.
  Variable δ : gname.
  Local Notation active := (activation_path relay_frame nat).
  Local Notation state := (extended_context active nat).
  Local Notation engine := (outer_engine sc space).
  Local Notation hold := (root γ).
  Local Notation shared := (physical δ (graph_runtime binding_heap γ id (relay_extra γ))).
  Local Notation source := (stack_call relay_lowered δ).
  Local Notation enter := (activation_binding (Frame:=relay_frame) id source).
  Local Notation publish := (publish_logical (Σ:=Σ) (O:=nat) (E:=nat)).

  Lemma enter_outer :
    ⊢ activation_spec engine id relay_calls shared hold enter.
  Proof.
    iApply (implement_activation _ _ _ _ _ _ (outer_routes sc space)).
    by iApply relay_call_spec.
  Qed.

  (* The input and the activation may refer to the same identity.
     Each has its own roots, even when the result aliases an input. *)
  Definition extended_argument named env args :=
    (⌜env = extended_environment ∧ args = extended_inputs named⌝ ∗
       list_roots γ (9 :: 11 :: operand_ids named))%I.
  Definition outer_lease (fn : nat) (_ : active) := (⌜fn = 10⌝ : iProp Σ)%I.
  Definition cached_storage defs token :=
    (⌜defs = 16 ∧ ∃ named, token = supplied_storage named⌝ ∗
       list_roots γ (storage_ids defs token))%I.

  Definition outer_load : binding Σ bool (api_result (option state) nat) :=
    evaluation_update (λ named, Returned (loaded_context named space)).
  Definition outer_stop : binding Σ (nat * active) unit := evaluation_update (λ _, tt).
  Definition outer_release : binding Σ state unit := evaluation_update (λ _, tt).

  Hypothesis Hdrop : defers_outer sc.

  Lemma outer_load_spec :
    ⊢ extended_setup_spec engine id relay_calls shared hold outer_lease
      cached_storage extended_argument 1 outer_load.
  Proof.
    iIntros "!>" (named env args w _) "([-> ->] & Hinputs) [Ht [Hg He]]".
    iDestruct "Hg" as (rs) "[Hs _]".
    iMod (acquire_list_roots γ _ rs _ (setup_storage_live named w) with "Hs") as "[Hs Htokens]".
    iAssert (⌜prepare_extended engine extended_environment (extended_inputs named)
      w (Returned (loaded_context named space)) w⌝)%I as %Hstep.
    { iPureIntro. by apply (extended_load sc space Hdrop named w). }
    rewrite /run_effect /outer_load /evaluation_update /=.
    rewrite /loaded_context. rewrite /loaded_context in Hstep.
    destruct (has_vector_space named space).
    - iMod (acquire_list_roots γ _ _ _ (setup_function_live named w) with "Hs") as "[Hs Ha]".
      iModIntro. iExists w. iSplit; first done. iFrame "Ht He".
      iSplitR "Hs"; last by iExists _; iFrame.
      iSplitL "Hinputs"; first by iFrame.
      iSplitL "Ha".
      + iSplit; first by iPureIntro; apply outer_selected.
        iSplitL "Ha"; last done. by iApply list_roots_cons.
      + iFrame "Htokens". iPureIntro. split; [done|by exists named].
    - iMod (release_list_roots with "Hs Htokens") as "Hs".
      iModIntro. iExists w. iSplit; first done. iFrame "Ht He".
      iSplitR "Hs"; [by iFrame|by iExists _; iFrame].
  Qed.

  Lemma outer_stop_spec :
    ⊢ finish_spec engine id shared hold outer_lease outer_stop.
  Proof.
    iIntros "!>" ([fn a] w err) "Ha %Hfn [Ht [Hg He]]".
    cbn [fst] in Hfn. subst fn.
    iDestruct "Hg" as (rs) "[Hs Herr]".
    iMod (release_list_roots γ _ _ (path_function a :: path_values a) with "Hs [Ha]") as "Hs".
    { by iApply list_roots_cons. }
    iModIntro. iExists w. iSplit; first by iPureIntro; apply Hdrop; set_solver.
    iFrame "Ht He". iExists _. by iFrame.
  Qed.

  Lemma outer_release_spec :
    ⊢ operand_release_spec engine shared cached_storage outer_release.
  Proof.
    iIntros "!>" ([d [token [fn a]]] w err) "[%Htoken Htokens] [Ht [Hg He]]".
    cbn [fst snd] in Htoken. destruct Htoken as [-> [named ->]].
    iDestruct "Hg" as (rs) "[Hs Herr]".
    iMod (release_list_roots with "Hs Htokens") as "Hs".
    iModIntro. iExists w. iSplit.
    - iPureIntro. change (release_operands engine (prepared_outer named) err w w).
      by apply extended_release.
    - iFrame "Ht He". iExists _. by iFrame.
  Qed.

  Definition outer_entry :=
    publish_binding (extended_binding outer_load enter outer_stop outer_release)
      (optional_publisher None publish).

  Theorem outer_extended_spec :
    ⊢ extended_spec engine shared extended_argument 1 (graph_reference γ) outer_entry.
  Proof.
    iApply (implement_extended engine id relay_calls shared hold outer_lease
       cached_storage extended_argument 1).
    - by iApply outer_load_spec.
    - by iApply enter_outer.
    - by iApply outer_stop_spec.
    - by iApply outer_release_spec.
    - iApply publish_optional; first done. by iApply logical_publication.
  Qed.
End Bindings.
