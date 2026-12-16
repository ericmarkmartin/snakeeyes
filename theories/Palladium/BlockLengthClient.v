From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Result Effects EffectTrace.
From SnakeEyes.Iris Require Import Ownership RootList GraphBootstrap.
From SnakeEyes.Palladium Require Import Language Resources Typing WorldEvidence Safety
  Expression ExpressionEffects ExpressionGraph ScalarObservation ScalarClient
  FixedFrame ScalarTrace
  SavedGlobalModel BoxedModel BoxedHeap BoxedSupport BlockLengthSlot BlockLengthService.

(* The original register caller uses the same scalar entry. This
   small profile has no callback instructions of its own. Nested
   calls occur inside the dispatched block. *)
Definition measure_runtime mode : runtime_model binding_state nat measure_slot Empty_set :=
  RuntimeModel 1000 measure_lookup measure_missing (measure_handler mode)
    (λ f : Empty_set, match f with end) (λ _ _ w out t, out = Raised 18 ∧ t = w)
    (λ _ e, e = 7 ∨ e = 18 ∨ e = 19).

Definition observed_read mode w : outcome nat :=
  match w with
  | PickInstalled => Returned 300%Z
  | PickAndRaise => Raised 7
  | EchoInstalled =>
      match mode with
      | CacheHit => Returned 7%Z
      | BadSize => Raised 18
      | OutOfMemory => Returned 300%Z
      end
  end.

Definition read_pair mode keep w :=
  repeated_answer keep (observed_read mode w) (observed_read mode EchoInstalled).

Lemma read_at mode w :
  effect_at (observed_scalar (size_action (measure_runtime mode) 2))
    w (tagged_exit ScalarValue (observed_read mode w)) EchoInstalled.
Proof. have H := measure_at mode w. destruct mode,w; exact H. Qed.

Section Client.
  Context `{!objectsG Σ nat, !ghost_varG Σ (machine_state binding_state nat)}.
  Variable γ : object_names.
  Variable δ : gname.
  Variable mode : length_mode.

  Lemma measured_twice keep w :
    typed (measure_runtime mode) γ δ integer_heap (integer_extra γ)
      (known_world 2 w) (repeated_read keep)
      (world_result EchoInstalled (read_pair mode keep w)).
  Proof.
    have H := type_repeated_read (measure_runtime mode) γ δ integer_heap (integer_extra γ)
      2 keep w (observed_read mode w) (observed_read mode EchoInstalled) EchoInstalled
      EchoInstalled (measure_size_spec γ mode δ) (read_at mode w) (λ _ _, read_at mode _).
    by rewrite /read_pair; destruct (observed_read mode w).
  Qed.
End Client.

Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state binding_state nat)].

Theorem measured_twice_safe mode keep w :
  let answer := read_pair mode keep w in
  adequate (Λ:=palladium (measure_runtime mode)) NotStuck
    (Running [2] (repeated_read keep)) (w,None)
    (λ out σ, out = answer ∧ σ = (EchoInstalled,pending answer) ∧ exit_valid integer_heap out σ).
Proof.
  intros answer.
  have Hlive : Forall (live (integer_heap w)) (integer_reserve ++ [2]).
  { constructor; first by exists (global_plain []).
    constructor; first by exists (global_plain []).
    constructor; first by exists (global_plain []).
    constructor; [by exists global_receiver|done]. }
  apply (typed_state_adequacy (measure_runtime mode) integer_heap resources). iIntros (δ).
  iMod (bootstrap_graph (integer_heap w) (list_to_set_disj (integer_reserve ++ [2]))
    (integer_closed w)) as (γ) "([Hs Hfacts] & _ & Hroots)".
  { intros y Hy. rewrite elem_of_list_to_set_disj in Hy.
    rewrite Forall_forall in Hlive. by apply Hlive. }
  iEval (rewrite roots_from_multiset list_roots_app) in "Hroots".
  iDestruct "Hroots" as "[Hreserve Hheld]". iModIntro.
  iExists γ, (integer_extra γ), (known_world 2 w), (world_result EchoInstalled answer).
  iFrame "Hheld". iSplit; first done. iSplit; first by iPureIntro; apply measured_twice.
  iSplitL "Hs Hfacts Hreserve".
  { iFrame "Hfacts Hreserve". iExists _. by iFrame. }
  rewrite known_world_evidence. iSplit; first done.
  iIntros (after out) "Hw [%Ha %Ho]". subst after out.
  iDestruct (graph_exit integer_heap resources γ (integer_extra γ) EchoInstalled answer
    with "Hw") as %Hvalid. done.
Qed.

Theorem measured_twice_steps mode keep w :
  fixed_frame (measure_runtime mode) (Running [2] (repeated_read keep)) (w,None)
    (read_steps (observed_read mode w) (observed_read mode EchoInstalled))
    (read_pair mode keep w) (EchoInstalled,pending (read_pair mode keep w)).
Proof.
  have H := fixed_repeated_read (measure_runtime mode) keep 2 w
    (observed_read mode w) (observed_read mode EchoInstalled) EchoInstalled
    EchoInstalled (read_at mode w) (λ _ _, read_at mode _).
  by rewrite /read_pair; destruct (observed_read mode w).
Qed.

Example two_different_lengths :
  fixed_frame (measure_runtime CacheHit) (Running [2] (repeated_read true))
    (PickInstalled,None) 4 (Returned 300%Z) (EchoInstalled,None) ∧
  fixed_frame (measure_runtime CacheHit) (Running [2] (repeated_read false))
    (PickInstalled,None) 4 (Returned 7%Z) (EchoInstalled,None).
Proof. split; apply measured_twice_steps. Qed.

Example error_stops_either_read keep :
  fixed_frame (measure_runtime BadSize) (Running [2] (repeated_read keep))
    (PickAndRaise,None) 2 (Raised 7) (EchoInstalled,Some 7) ∧
  fixed_frame (measure_runtime BadSize) (Running [2] (repeated_read keep))
    (PickInstalled,None) 3 (Raised 18) (EchoInstalled,Some 18).
Proof. split; apply measured_twice_steps. Qed.
