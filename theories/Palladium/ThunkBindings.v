From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects FrameScopes Evaluation.
From SnakeEyes.Iris Require Import Contract Argument Ownership GraphRoots GraphHandles Reference
  Size Interop Loan Publication ObjectCall Evaluation.
From SnakeEyes.Palladium Require Import Language Binding StackWP SavedGlobalModel
  RelayBinding RelayTyping RelaySafety EvaluationEntry EvaluationFrame EvaluationCode ThunkEvaluation.

Section Bindings.
  Context `{!objectsG Σ nat, !invGS Σ, !ghost_varG Σ (machine_state binding_state nat)}.
  Variable sc : thunk_scopes.
  Variable γ : object_names.
  Variable δ : gname.
  Local Notation active := (activation_path relay_frame nat).
  Local Notation engine := (thunk_engine sc).
  Local Notation hold := (root γ).
  Local Notation shared := (physical δ (graph_runtime binding_heap γ id (relay_extra γ))).
  Local Notation source := (stack_call relay_lowered δ).
  Local Notation enter := (activation_binding (Frame:=relay_frame) id source).
  Local Notation owns := (logical_handle hold).
  Local Notation publish := (publish_logical (Σ:=Σ) (O:=nat) (E:=nat)).

  Lemma enter_thunk :
    ⊢ activation_spec engine id relay_calls shared hold enter.
  Proof. iApply (implement_activation _ _ _ _ _ _ (relay_routes sc)). by iApply relay_call_spec. Qed.

  (* One loan protects the exposed frame and another protects its
     callable. Reading an activation does not make it executable. *)
  Definition thunk_receiver (h f : nat) :=
    (⌜h = f ∧ f = 6⌝ ∗ hold f ∗ hold 3)%I.
  Definition inspect_thunk : binding Σ nat active :=
    reindex_binding identity_binding (λ _, thunk_site).

  Lemma read_thunk :
    ⊢ inspect_spec engine id relay_calls shared hold thunk_receiver inspect_thunk.
  Proof.
    iIntros "!>" (h f a w Hentry) "(%Hh & Hf & H3) Hw".
    apply authorized_thunk in Hentry as [-> [-> _]].
    iFrame "Hw". iSplit; first done.
    rewrite /active_loans /positional_refs /= right_id.
    iFrame "H3". iIntros "H3". by iFrame.
  Qed.

  Definition thunk_frame_entry :=
    publish_binding (loan_binding inspect_thunk enter) publish.

  Theorem thunk_frame_spec :
    ⊢ frame_spec engine shared thunk_receiver
      (owned_binding (@eq (option nat)) owns thunk_frame_entry).
  Proof.
    iApply (implement_frame engine id relay_calls shared hold thunk_receiver).
    - by iApply read_thunk.
    - by iApply enter_thunk.
    - by iApply logical_publication.
  Qed.

  Definition thunk_input (arg env : environment nat) :=
    (⌜arg = env ∧ env = thunk_environment⌝ ∗ hold 4 ∗ hold 11)%I.
  Definition thunk_lease (fn : nat) (a : active) := (⌜fn = 3 ∧ a = thunk_site⌝ : iProp Σ)%I.

  (* The registry lends its function by acquiring one new root.
     Run the graph operations on logical identities. *)
  Definition load_thunk : binding Σ (environment nat) (api_result (nat * active) nat).
  Proof.
    refine {| run := λ _ Φ, run (graph_pin γ) (Some 3) (λ _, Φ (Returned (3,thunk_site))) |}.
    iIntros (arg Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (_) "Hr". by iApply "Hk".
  Defined.

  Definition release_thunk : binding Σ (nat * active) unit :=
    reindex_binding (graph_drop γ) (λ p, Some p.1).

  Lemma load_thunk_spec :
    ⊢ setup_spec engine id relay_calls shared hold thunk_lease thunk_input load_thunk.
  Proof.
    iIntros "!>" (h env w _) "([-> ->] & H4 & H11) [Ht [Hgraph Hex]]".
    iDestruct "Hgraph" as (rs) "[Hs _]".
    iApply (run_pin γ _ _ _ _ with "Hs"); first by exists (global_plain [4;11]).
    iIntros "Hs H3". iExists w. iSplit; first by iPureIntro; apply thunk_prepared.
    iFrame "Ht Hex H4 H11". iSplitL "H3".
    - rewrite /prepared /active_loans /positional_refs /=. by iFrame.
    - iExists _. by iFrame.
  Qed.

  (* This instance defers collection on release. The general setup
     theorem also permits a reentrant release implementation. *)
  Lemma release_thunk_spec :
    (∀ w err, FrameScopes.release sc 3 err w w) ->
    ⊢ finish_spec engine id shared hold thunk_lease release_thunk.
  Proof.
    intros Hdrop. iIntros "!>" ([fn a] w err) "Ha %Hlease [Ht [Hg Hex]]".
    cbn [fst snd] in Hlease. destruct Hlease as [-> ->]. iDestruct "Ha" as "[H3 _]".
    iDestruct "Hg" as (rs) "[Hs Hr]".
    iApply (run_drop γ _ _ 3 _ with "Hs H3"). iIntros "Hs".
    iExists w. iSplit; first by iPureIntro; apply Hdrop.
    iFrame "Ht Hex". iExists _. by iFrame.
  Qed.

  Definition thunk_code_entry :=
    publish_binding (evaluation_binding load_thunk enter release_thunk) publish.

  Theorem thunk_code_spec :
    (∀ w err, FrameScopes.release sc 3 err w w) ->
    ⊢ eval_spec engine shared thunk_input
      (owned_binding (@eq (option nat)) owns thunk_code_entry).
  Proof.
    intros Hdrop.
    iApply (implement_evaluation engine id relay_calls shared hold thunk_lease thunk_input).
    - by iApply load_thunk_spec.
    - by iApply enter_thunk.
    - by iApply release_thunk_spec.
    - by iApply logical_publication.
  Qed.
End Bindings.
