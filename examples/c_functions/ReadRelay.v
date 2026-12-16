From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop NativeExamples CallStack
  Participants CallExecution ExceptionStack.
From SnakeEyes.Iris Require Import Ownership Size Interop ExceptionStack.
From SnakeEyes.Palladium Require Import Language Execution Binding ExpressionProduct StackWP StackGraph
  StackProgram Phases PhaseWP PhaseRuns HandlerAssets JobFrame JobFrameRuns JobFrameWP StatementFrame
  HandledProgram ReaderManager ReaderRelay ReaderRelaySafety.
From SnakeEyes.CAPI Require Import NativeMachine NativeStart NativePair NativeReturn NativeHistory
  NativeResume NativeFallback.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackExecution MixedWP
  NullaryForward NullableForward HandledClient ReadDuringClient ReaderTable.

Local Open Scope nat_scope.

Section Calls.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable client api : addr.
  Variable choice : reading_case.
  Local Notation world := (unit * state)%type.
  Local Notation reads := (compiled_reads ptr client api).
  Local Notation jobs := (reading_jobs reads choice).
  Local Notation python := (reading_python reads choice).
  Local Notation registered := (λ v : world,registered_reader client api v.2).
  Local Notation choose := (reading_route registered).
  Local Notation retain := (λ (_ : nat) (w : unit),w).
  Local Notation fail := (reject_call (W:=unit) 13).
  Local Notation native := (methods ptr syms retain fail).
  Definition compiled_reading := mixed choose python native.
  Local Notation p := compiled_reading.
  Local Notation m := (stack_semantics p).
  Local Notation code := (method_body syms Relay).

  (* Installation checks the reachable code before exposing the
     Python closure. No promise about an arbitrary C address is
     needed when proving the suspended relay frame is preserved. *)
  Lemma forwarded_reads v :
    registered v = true -> exact_reads reads v.
  Proof.
    destruct v as [w σ]. intros Hready t x u.
    apply registered_shape in Hready as (fn & Hfn & Hbody & Hapi).
    rewrite /compiled_reads /handled_client.
    rewrite (nullable_run ptr api (λ _ : unit,visible_handler t)
      client fn Hbody σ Hfn Hapi w None x (u,None)). naive_solver.
  Qed.

  Lemma reader_unavailable f xs v r u :
    enter m OtherEntry f xs v r u <-> r = Raised 13 ∧ u = v.
  Proof.
    destruct v as [w σ], u as [a τ].
    rewrite (unavailable_run choose python ptr (method_entry ptr syms)
      (method_import ptr syms retain) fail).
    unfold reject_call. cbn [fst snd]. naive_solver.
  Qed.

  Lemma reader_frame :
    retains_frame choose python ptr syms retain fail.
  Proof.
    intros x σ a b hs w r u mid _ Hslots Hrun.
    have Hstate : mid = entry_state σ hs.
    { destruct (choose x [] (w,entry_state σ hs)) as [[]|k|] eqn:Hsel.
      - apply reading_selected in Hsel as [-> [_ Hreg]].
        apply (reading_closure_at reads choice native registered _ Hreg
          (forwarded_reads _ Hreg)) in Hrun as [_ [= _ ->]]. done.
      - by destruct (reading_unary _ _ _ _ _ Hsel) as (? & ?).
      - rewrite (call_selected m _ _ _ _ Hsel) reader_unavailable in Hrun.
        by destruct Hrun as [_ [= _ ->]]. }
    subst mid. destruct (release_pair code _ _ _ _ _ _ eq_refl Hslots) as (τ & Hfree & _).
    by exists τ.
  Qed.

  (* The two getter calls use the same table as the suspended
     relay. Completed executions have exactly one pair of released
     automatic variables, regardless of the selected exception path. *)
  Lemma reader_execution w σ r u τ :
    linked syms σ -> registered_reader client api σ = true ->
    call m 69 [68] (w,σ) r (u,τ) <->
      r = reading_answer (reading_prediction choice) ∧ u = w ∧
      frame_change code NULL_loc (address_of ptr 68) σ τ.
  Proof.
    intros Hlink Hreg.
    rewrite (call_selected m 69 [68] (w,σ) (NativeEntry Relay) eq_refl)
      (execute_relay choose python ptr syms retain fail _ _ _ _ _ _ _ Hlink).
    have Hclosure hs := reading_closure_at reads choice native registered
      (w,entry_state σ hs) Hreg (forwarded_reads (w,entry_state σ hs) Hreg).
    split.
    - intros (a & b & hs & mid & Hslots & Hrun & Hfree).
      apply (Hclosure hs) in Hrun as [-> [= -> ->]]. split; first done. split; first done.
      by exists a,b,hs.
    - intros [-> [-> (a & b & hs & Hslots & Hfree)]].
      exists a,b,hs,(entry_state σ hs). split; first done. split; last done.
      by apply Hclosure.
  Qed.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (handler_stack nat), !invGS Σ,
    !ghost_varG Σ (machine_state world nat)}.
  Variable γ : object_names.
  Variable δ : gname.
  Local Notation heap := (λ _ : world,probe_heap).
  Definition reader_linked (v : world) := linked syms v.2 ∧ handled_link client api v.2.
  Local Notation extra := (λ (v : world) (_ : option nat),(⌜reader_linked v⌝%I : iProp Σ)).
  Local Notation core := (graph_runtime heap γ id extra).

  Lemma reader_table :
    ⊢ method_table syms core.
  Proof.
    iIntros "!>" (w σ e) "[Hs %Hlink]". iSplit; first by iPureIntro; apply Hlink.
    iIntros (τ Htable). iFrame. iPureIntro.
    unfold reader_linked, linked, handled_link. cbn [snd]. by rewrite Htable.
  Qed.

  Theorem reader_calls :
    ⊢ call_spec m (physical δ core) (root γ) (stack_call p δ).
  Proof.
    iApply (link_generated_methods choose python ptr syms retain fail δ core (root γ)).
    - apply reading_unary.
    - apply reader_frame.
    - iApply reader_table.
    - iIntros "!>" (x w σ) "Hx [Hstate Hex]".
      iDestruct "Hstate" as (rs) "[Hs _]".
      iMod (root_duplicate with "Hs Hx") as "(Hs & Hx & Hy)".
      iModIntro. iFrame "Hx Hy Hex". iExists _. by iFrame.
    - iIntros "!>" ([]) "_".
      iApply (task_body choose jobs statement_reply native tt δ core (root γ)).
      iApply (reading_task reads choice registered reader_linked γ δ).
      + intros v [_ Hv]. exact (reads_exact ptr client api v Hv).
      + intros s v err Φ [_ Hv]. exact (reads_wp ptr client api δ s v err Φ Hv).
    - iApply (wp_unavailable choose python ptr (method_entry ptr syms)
        (method_import ptr syms retain) fail δ core (root γ)).
      iApply (graph_fallback γ heap extra m (λ f xs,extend_effect (fail f xs)) δ 13).
      + intros f xs [w σ] r [u τ] _. unfold extend_effect, reject_call. cbn [fst snd]. naive_solver.
      + intros f xs v _. by apply reader_unavailable.
      + intros v. apply live_marker.
      + by iIntros (v) "$".
  Qed.
End Calls.

Definition reader_mixed ptr syms client api verdict :=
  compiled_reading ptr syms client api (UseService verdict).
