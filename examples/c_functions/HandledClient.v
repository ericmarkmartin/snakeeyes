From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects ExceptionStack.
From SnakeEyes.Iris Require Import Contract Ownership RootList Size Reference ExceptionStack.
From SnakeEyes.Palladium Require Import Language Binding HandlerAssets SequentialWP
  Phases PhaseWP PhaseRuns HandledRead.
From SnakeEyes.CAPI Require Import NativeMachine.
From SnakeEyes.Examples.State Require Import Code.
From SnakeEyes.Examples.CFunctions Require Import NullaryForward NullableReader NullableForward.

(* The generated helper invokes PyErr_GetHandledException. Its
   trusted import reads the visible handler without disturbing any
   indicator. The returned optional pointer is decoded injectively. *)
Definition handled_link (client api : addr) (σ : state) :=
  σ.(st_fntbl) !! client = Some (impl_client_get_handled (fn_loc api)) ∧
  σ.(st_fntbl) !! api = None.

Section Client.
  Context {W Id : Type}.
  Variable ptr : pointers Id.
  Variable client api : addr.
  Variable scope : W -> handler_stack Id.
  Local Notation runtime := (machine_state (W * state) Id).
  Definition handled_client :=
    nullable_job ptr api (λ w,visible_handler (scope w)) client.

  Lemma handled_raw w σ err x τ :
    handled_link client api σ ->
    job_finishes handled_client ((w,σ),err) x τ <->
      x = visible_handler (scope w) ∧ τ = ((w,σ),err).
  Proof.
    intros [Hclient Hapi].
    exact (nullable_run ptr api _ client _ (handled_forwards api) σ Hclient Hapi w err x τ).
  Qed.

  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ nat (handler_stack Id),
    !invGS Σ, !ghost_varG Σ runtime}.
  Variable γ : object_names.
  Variable δ : gname.
  Variable heap : W * state -> object_heap Id.
  Variable extra : W * state -> option Id -> iProp Σ.
  Local Notation handlers := (λ w : W * state, scope w.1).
  Local Notation assets := (read_resources γ handlers extra).
  Local Notation core := (graph_runtime heap γ id assets).

  (* Same ownership and exception protocol as the logical reader.
     The implementation proof only needs the function table. *)
  Theorem handled_client_wp :
    (∀ w err, extra w err -∗ ⌜handled_link client api w.2⌝ ∗ extra w err) ->
    ⊢ read_handled_spec γ handlers (physical δ core) (job_binding δ (λ _,handled_client)).
  Proof.
    intros Hlink. apply (read_handled_wp _ _ _ _ _ _ (λ w,handled_link client api w.2) Hlink).
    intros [w σ] err Φ [Hclient Hapi].
    iIntros "Ht H". iApply (nullable_wp ptr api (λ v,visible_handler (scope v))
      client _ (handled_forwards api) σ Hclient Hapi δ w err with "Ht H").
  Qed.
End Client.
