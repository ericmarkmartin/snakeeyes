From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop NativeExamples CallStack
  Participants CallExecution NativeStack.
From SnakeEyes.Palladium Require Import Expression ExpressionProduct FrameControl StackProgram
  ParticipantSum ParticipantExtension TailService TailExtension RetryProjection
  GetattrService GetattrExtension GetterHeap GetterModel GetterProgram EagerProgram.
From SnakeEyes.CAPI Require Import NativeMachine.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection
  ServiceCallbacks GetterHistory.

Local Open Scope nat_scope.

Module EagerC.
  Definition world := ((access_state * list nat) * state)%type.
  Definition lifted kind := extended_api (Aux:=list nat) (Eager.api kind).
  Definition choose := method_select (Aux:=list nat) Eager.dispatch.
  Definition reject := extended_fallback (Aux:=list nat) (reject_call (W:=access_state) 7).
  Definition frames kind := frame_participant (lifted kind) Eager.bodies.
  Definition plan (v : world) := access_plan (erase v).
  Definition pair := tail_service plan.
  Definition clear := extend_release (S:=state) (extend_release (S:=list nat) Eager.clear).
  Definition arity := extend_arity (S:=state) (extend_arity (S:=list nat) Eager.arity).
  Definition reader (v : world) := Eager.reader (erase v).
  Definition builtin := AttrService.service reader Eager.missing clear arity.
  Definition services := participant_sum pair builtin.
  Definition host kind := participant_sum (frames kind) services.
  Definition native (ptr : pointers nat) syms := methods ptr syms log_hold reject.
  Definition stack kind ptr syms := mixed choose (host kind) (native ptr syms).
  Definition semantics kind ptr syms := stack_semantics (stack kind ptr syms).
  Definition calls kind ptr syms := call (semantics kind ptr syms).

  Definition frame_member kind := left_member (frames kind) services.
  Definition group_member kind ptr syms :=
    nested_member (right_member (frames kind) services)
      (python_member choose (host kind) (native ptr syms)).
  Definition pair_member kind ptr syms :=
    nested_member (left_member pair builtin) (group_member kind ptr syms).
  Definition builtin_member kind ptr syms :=
    nested_member (right_member pair builtin) (group_member kind ptr syms).

  Lemma clear_exact e v t : clear e v t <-> t = v.
  Proof.
    destruct v as [[w l] σ], t as [[u k] τ].
    change ((u = w ∧ k = l) ∧ τ = σ <-> ((u,k),τ) = ((w,l),σ)). naive_solver.
  Qed.

  Lemma arity_exact raw v e t : arity raw v e t <-> e = 7 ∧ t = v.
  Proof.
    destruct v as [[w l] σ], t as [[u k] τ].
    change (((e = 7 ∧ u = w) ∧ k = l) ∧ τ = σ <-> e = 7 ∧ ((u,k),τ) = ((w,l),σ)).
    naive_solver.
  Qed.

  (* Adding the C heap and private retain log leaves service steps
     unchanged. The nested requests still use the generated methods. *)
  Theorem layers kind :
    participant_extension erase service_fixed (Eager.host kind) (host kind).
  Proof.
    apply extension_members.
    - exact (extension_layers _ _ _ _ (extension_frame (list nat) (Eager.api kind) Eager.bodies)
        _ _ _ (extension_frame state (extend_expression (list nat) (Eager.api kind)) Eager.bodies)).
    - apply extension_members.
      + pose mid := (λ v : access_state * list nat, access_plan v.1).
        exact (extension_layers _ _ _ _ (extension_tail access_plan mid (λ _ _ _, eq_refl))
          _ _ _ (extension_tail mid plan (λ _ _ _, eq_refl))).
      + exact (extension_layers _ _ _ _
          (extension_getattr (S:=list nat) Eager.reader Eager.missing Eager.clear Eager.arity)
          _ _ _ (extension_getattr (S:=state)
            (λ v : access_state * list nat, Eager.reader v.1) Eager.missing
            (extend_release Eager.clear) (extend_arity Eager.arity))).
  Qed.

  Theorem project kind ptr syms f xs v r t :
    calls kind ptr syms f xs v r t -> installed syms v ->
    Eager.calls kind f xs (erase v) r (erase t) ∧ stable v t.
  Proof.
    apply (project_service_calls Eager.dispatch (Eager.host kind) (host kind)
      (reject_call 7) ptr syms log_hold Eager.unary (λ _ _, eq_refl) (layers kind)).
  Qed.
End EagerC.
