From caesium Require Import notation tactics.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants
  CallExecution ParticipantRuns.
From SnakeEyes.CAPI Require Import NativeMachine NativeFocus NativeRuns.

Definition closing rf v := to_rtstmt rf (Return (Val v)).
Definition released rf σ τ :=
  free_blocks σ.(st_heap) StackAlloc rf.(rf_locs) τ.(st_heap) ∧ τ.(st_fntbl) = σ.(st_fntbl).

(* No assumption that the resumed heap is the entry heap. A valid
   return must free this frame's automatic objects in the actual heap. *)
Lemma closing_focus rf v K e :
  closing rf v = plug K e -> to_val e = None -> K = [].
Proof.
  have H : @ectx_language.sub_redexes_are_values c_ectx_lang (closing rf v).
  { apply ectxi_language_sub_redexes_are_values. intros [[]|[]] u Heq;
      try discriminate. injection Heq as _ <-. by eexists. }
  apply (H K e).
Qed.

Lemma closing_instruction rf v σ next τ :
  c_step (closing rf v) σ next τ <->
  next = of_val v ∧ released rf σ τ.
Proof.
  split.
  - intros [K e u Heq -> H].
    have Hnil : K = [] by eapply (closing_focus rf v K e);
      [exact Heq|eapply head_nonvalue; by exists σ,u,τ].
    subst K. change (closing rf v = e) in Heq.
    subst e. apply runtime_stmt_inv in H. inv_stmt_step. done.
  - destruct τ as [hs ft]. intros [-> [H Heq]]. cbn in Heq. subst ft.
    apply (under_context [] _ _ _ _). apply (StmtStep (Return (Val v)) rf). by apply ReturnS.
Qed.

Lemma closing_import rf v K a vs :
  plug K (invoke_c a vs) ≠ closing rf v.
Proof.
  intros H. have Hnil := closing_focus rf v K (invoke_c a vs) (eq_sym H) eq_refl.
  by subst K.
Qed.

Section Runs.
  Context {W Id Frame Native A B : Type}.
  Variable choose : Id -> list Id -> W * state -> destination Frame Native.
  Variable python : participant (W * state) Id Id Frame A B.
  Variable ptr : pointers Id.
  Variable launch : Native -> Id -> list Id -> option runtime_expr.
  Variable imports : addr -> list val -> W -> option Id -> service Id -> W -> Prop.
  Variable fallback : positional (W * state) Id Id.
  Local Notation native := (native_with_fallback ptr launch imports fallback).
  Local Notation p := (mixed choose python native).
  Local Notation run e := (body_run p (inr (Running e))).

  Lemma run_closing rf r σ w out u τ :
    run (closing rf (exit_value ptr r)) ((w,σ),pending r) out (u,τ) <->
    out = r ∧ u = w ∧ released rf σ τ.
  Proof.
    rewrite (unfold_native choose python native). split.
    - intros (act & after & H & Hrest). cbn [caesium_participant move] in H.
      inversion H; subst.
      + match goal with H : c_step _ _ _ _ |- _ =>
          apply closing_instruction in H as [-> Hfree] end.
        apply (run_return choose python ptr launch imports fallback) in Hrest as [-> [= -> ->]].
        done.
      + exfalso. by eapply closing_import.
      + exfalso. by eapply closing_import.
    - intros [-> [-> H]]. exists (Continue (Running (of_val (exit_value ptr r))) (pending r)),(w,τ).
      split; first by apply Instruction, closing_instruction.
      by apply run_return.
  Qed.
End Runs.
