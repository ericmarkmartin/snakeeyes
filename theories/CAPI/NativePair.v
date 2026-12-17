From caesium Require Import notation tactics.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants CallExecution.
From SnakeEyes.CAPI Require Import NativeMachine NativeFocus NativeRuns NativeCells
  NativeBlocks NativeStart NativeReturn.

Lemma goto_code rf b s σ :
  rf.(rf_fn).(f_code) !! b = Some s ->
  reduces (to_rtstmt rf (Goto b)) σ (to_rtstmt rf s) σ.
Proof.
  intros H next τ. split.
  - intros Hstep. apply runtime_stmt_inv in Hstep. inv_stmt_step. done.
  - intros [-> ->]. apply StmtStep. by apply GotoS.
Qed.

Lemma sequence_code rf v s σ :
  reduces (to_rtstmt rf (ExprS (Val v) s)) σ (to_rtstmt rf s) σ.
Proof.
  intros next τ. split.
  - intros Hstep. apply runtime_stmt_inv in Hstep. inv_stmt_step. done.
  - intros [-> ->]. apply StmtStep. apply ExprSS.
Qed.

Definition pair_frame fn a b := entered_frame fn [a;b].
Definition pair_values self obj := [val_of_loc self; val_of_loc obj].
Definition pair_layout (fn : function) := fn.(f_args).*2 = [void*;void*].

Definition pair_storage fn self obj σ a b hs :=
  arguments fn (pair_values self obj) σ [a;b] hs.

Lemma read_second fn self obj σ a b hs :
  pair_layout fn ->
  pair_storage fn self obj σ a b hs ->
  has_layout_loc b (ot_layout PtrOp) ∧ stack_bytes b (val_of_loc obj) 0 hs.(hs_heap).
Proof.
  intros Hlayout [Hl Ha]. unfold pair_layout in Hlayout. rewrite Hlayout in Hl.
  split.
  - inversion Hl as [|? ? ? ? ? Htail]; subst. by inversion Htail.
  - exact (proj1 (two_stack_slots _ _ _ _ _ _ (ot_layout PtrOp) (ot_layout PtrOp) Ha
      (val_of_loc_n_length _ _) (val_of_loc_n_length _ _))).
Qed.

Lemma release_pair fn self obj σ a b hs :
  pair_layout fn ->
  pair_storage fn self obj σ a b hs ->
  ∃ τ, released (pair_frame fn a b) (entry_state σ hs) τ ∧
    τ.(st_heap).(hs_heap) = σ.(st_heap).(hs_heap).
Proof.
  intros Hlayout [_ Ha]. unfold pair_layout in Hlayout.
  destruct (two_stack_slots _ _ _ _ _ _ (ot_layout PtrOp) (ot_layout PtrOp) Ha
    (val_of_loc_n_length _ _) (val_of_loc_n_length _ _)) as [_ (ht & Hfree & Heq)].
  exists (entry_state σ ht). split; last done.
  unfold released, pair_frame, entered_frame. cbn [rf_locs]. by rewrite Hlayout.
Qed.

Section Pairs.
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

  Lemma run_pair f fn self obj σ w out after :
    σ.(st_fntbl) !! f = Some fn -> fn.(f_local_vars) = [] -> pair_layout fn ->
    run (invoke_c f (pair_values self obj)) ((w,σ),None) out after <->
    ∃ a b hs, pair_storage fn self obj σ a b hs ∧
      run (entry_code fn [a;b]) ((w,entry_state σ hs),None) out after.
  Proof.
    intros Hfn Hlocal Hlayout. unfold pair_layout in Hlayout.
    rewrite (run_entry choose python ptr launch imports fallback _ _ _ _ _ _ _ _ Hfn Hlocal).
    - split.
      + intros (ls & hs & [Hl Ha] & Hrun).
        have Heq := Forall2_length _ _ _ Hl. rewrite Hlayout in Heq.
        destruct ls as [|a [|b [|c ls]]]; try discriminate.
        exists a,b,hs. by repeat split.
      + intros (a & b & hs & H & Hrun). by exists [a;b],hs.
    - rewrite Hlayout. repeat constructor.
  Qed.
End Pairs.
