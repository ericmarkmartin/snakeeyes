From caesium Require Import notation tactics.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants CallExecution.
From SnakeEyes.CAPI Require Import NativeMachine NativeFocus NativeRuns.

(* A reusable entry rule for generated functions without extra locals.
   Slots and allocation identities are still chosen by Caesium. *)
Definition install (fn : function) (ls : list loc) :=
  subst_function (zip fn.(f_args).*1 (val_of_loc <$> ls)) fn.

Definition entered_frame fn ls :=
  {| rf_fn := install fn ls; rf_locs := zip ls fn.(f_args).*2 |}.

Definition entry_code fn ls :=
  to_rtstmt (entered_frame fn ls) (Goto fn.(f_init)).

Definition entry_state σ hs := {| st_heap := hs; st_fntbl := σ.(st_fntbl) |}.

Definition arguments (fn : function) vs σ ls hs :=
  Forall2 has_layout_loc ls fn.(f_args).*2 ∧
  alloc_new_blocks σ.(st_heap) StackAlloc ls vs hs.

Lemma failure_step a fn vs σ :
  σ.(st_fntbl) !! a = Some fn -> Forall2 has_layout_val vs fn.(f_args).*2 ->
  runtime_step (invoke_c a vs) σ [] AllocFailed σ [].
Proof.
  intros Hfn Hv. apply ExprStep. by eapply CallFailS; [apply val_to_of_loc| | |].
Qed.

Lemma enter_step a fn vs σ ls hs :
  σ.(st_fntbl) !! a = Some fn -> fn.(f_local_vars) = [] ->
  Forall2 has_layout_val vs fn.(f_args).*2 -> arguments fn vs σ ls hs ->
  runtime_step (invoke_c a vs) σ [] (entry_code fn ls) (entry_state σ hs) [].
Proof.
  intros Hfn Hnone Hv [Hl Halloc]. apply ExprStep.
  eapply (CallS ls [] σ (st_heap σ) hs _ _ (fn_loc a) (entered_frame fn ls)
    fn (install fn ls) a); try done.
  - apply val_to_of_loc.
  - by rewrite (Forall2_length _ _ _ Hl) length_fmap.
  - by rewrite Hnone.
  - by rewrite Hnone /= !app_nil_r.
  - rewrite Hnone. constructor.
  - rewrite Hnone. constructor.
  - by rewrite Hnone /= app_nil_r.
Qed.

Lemma enter_inv a fn vs σ q τ :
  σ.(st_fntbl) !! a = Some fn -> fn.(f_local_vars) = [] ->
  runtime_step (invoke_c a vs) σ [] q τ [] ->
  (q = AllocFailed ∧ τ = σ) ∨
  ∃ ls hs, arguments fn vs σ ls hs ∧ q = entry_code fn ls ∧ τ = entry_state σ hs.
Proof.
  intros Hfn Hnone Hstep. apply runtime_expr_inv in Hstep.
  inv_expr_step; match goal with H : val_to_loc (val_of_loc _) = _ |- _ =>
    rewrite val_to_of_loc in H end; simplify_eq; last by left.
  right. rewrite Hnone in H5, H10. destruct lsv; last discriminate.
  inversion H10; subst. exists lsa,hs''. split; first by split.
  by rewrite Hnone /= !app_nil_r.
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

  Lemma run_entry a fn vs σ w err out after :
    σ.(st_fntbl) !! a = Some fn -> fn.(f_local_vars) = [] ->
    Forall2 has_layout_val vs fn.(f_args).*2 ->
    run (invoke_c a vs) ((w,σ),err) out after <->
    ∃ ls hs, arguments fn vs σ ls hs ∧
      run (entry_code fn ls) ((w,entry_state σ hs),err) out after.
  Proof.
    intros Hfn Hnone Hv.
    rewrite (run_instruction choose python ptr launch imports fallback [] _ _ _ _ w err out after
      (failure_step _ _ _ _ Hfn Hv)).
    split.
    - intros (q & τ & Hstep & Hrun).
      destruct (enter_inv _ _ _ _ _ _ Hfn Hnone Hstep) as [[-> ->]|(ls & hs & H & -> & ->)].
      + exfalso. by eapply allocation_failed.
      + by exists ls, hs.
    - intros (ls & hs & Ha & Hrun). exists (entry_code fn ls), (entry_state σ hs).
      split; last done. by eapply enter_step.
  Qed.
End Runs.
