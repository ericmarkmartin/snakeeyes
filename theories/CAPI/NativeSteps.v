From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants CallExecution.
From SnakeEyes.Palladium Require Import Language Execution StackWP.
From SnakeEyes.CAPI Require Import NativeMachine NativeActions NativeRuns NativeWP NativeCells
  NativeRead NativeReturn NativeStart.

(* A stretch with a unique successful continuation. Record actual
   states, including transient locks. An immediate service preserves
   the shared world and exception indicator. A function without
   arguments or locals has a unique frame on successful entry, but
   Caesium still permits the non-returning AllocFailed branch. *)
Section Steps.
  Context {W Id : Type}.
  Variable imports : addr -> list val -> W -> option Id -> service Id -> W -> Prop.
  Variable w : W.
  Variable err : option Id.

  Inductive proceeds : runtime_expr -> state -> runtime_expr -> state -> Prop :=
  | AtRest e σ : proceeds e σ e σ
  | DoStep K e σ q τ next υ :
      reduces e σ q τ ->
      proceeds (plug K q) τ next υ ->
      proceeds (plug K e) σ next υ
  | DoImport K a vs σ v next υ :
      σ.(st_fntbl) !! a = None ->
      serves imports a vs w err (Immediate v err) w ->
      proceeds (plug K (of_val v)) σ next υ ->
      proceeds (plug K (invoke_c a vs)) σ next υ
  | DoEmpty K a fn σ next υ :
      σ.(st_fntbl) !! a = Some fn -> fn.(f_args) = [] -> fn.(f_local_vars) = [] ->
      proceeds (plug K (entry_code fn [])) σ next υ ->
      proceeds (plug K (invoke_c a [])) σ next υ.

  Lemma read_value_in K ot l v n σ q τ :
    has_layout_val v (ot_layout ot) -> has_layout_loc l (ot_layout ot) -> mem_cast_id v ot ->
    stack_bytes l v n σ.(st_heap).(hs_heap) ->
    proceeds (plug K (of_val v)) σ q τ ->
    proceeds (plug K (read_value ot Na1Ord l)) σ q τ.
  Proof.
    intros Hv Hl Hcast Hb Hnext.
    refine (DoStep K _ _ _ _ _ _ (read_value_first ot l v n σ Hv Hl Hb) _).
    refine (DoStep K _ _ _ _ _ _ (read_value_second ot l v n
      (heap_fmap (heap_upd l v take_read) σ) Hv Hl Hcast (bytes_read _ _ _ _ Hb)) _).
    destruct σ as [[h m] ft]. unfold heap_fmap. cbn [st_heap hs_heap hs_allocs st_fntbl].
    by rewrite (bytes_restore _ _ _ _ Hb).
  Qed.

  Lemma read_in K l obj n σ q τ :
    has_layout_loc l (ot_layout PtrOp) ->
    stack_bytes l (val_of_loc obj) n σ.(st_heap).(hs_heap) ->
    proceeds (plug K (of_val (val_of_loc obj))) σ q τ ->
    proceeds (plug K (read_pointer Na1Ord l)) σ q τ.
  Proof.
    intros Hl Hb. exact (read_value_in K PtrOp l _ n σ q τ (val_of_loc_n_length _ _)
      Hl (mem_cast_id_loc _) Hb).
  Qed.
End Steps.

Section Calls.
  Context {W Id Frame Native A B : Type}.
  Variable choose : Id -> list Id -> W * state -> destination Frame Native.
  Variable python : participant (W * state) Id Id Frame A B.
  Variable ptr : pointers Id.
  Variable launch : Native -> Id -> list Id -> option runtime_expr.
  Variable imports : addr -> list val -> W -> option Id -> service Id -> W -> Prop.
  Variable fallback : positional (W * state) Id Id.
  Local Notation native := (native_with_fallback ptr launch imports fallback).
  Local Notation p := (mixed choose python native).
  Context `{!invGS Σ, !ghost_varG Σ (machine_state (W*state) Id)}.
  Variable δ : gname.
  Local Notation wp := (stack_wp p δ).
  Local Notation run e ks := (wp (Executing (inr (Running e)) ks)).
  Local Notation token := (machine_token (W:=W*state) (Id:=Id) δ).
  Implicit Types (Φ : api_result Id Id -> iProp Σ).

  Lemma wp_proceeds e σ q τ w err ks Φ :
    proceeds imports w err e σ q τ ->
    token ((w,σ),err) -∗
    (token ((w,τ),err) -∗ run q ks Φ) -∗
    run e ks Φ.
  Proof.
    intros H. induction H as [|K e σ u ρ next υ Hred Hrest IH|
      K a vs σ v next υ Haddr Hs Hrest IH|
      K a fn σ next υ Hfn Ha Hl Hrest IH].
    - iIntros "Ht Hk". by iApply "Hk".
    - iIntros "Ht Hk". iApply (wp_reduction choose python ptr launch imports fallback δ K
        _ _ _ _ _ _ _ _ Hred with "Ht"). iIntros "Ht". by iApply (IH with "Ht Hk").
    - iIntros "Ht Hk". iApply (wp_import choose python ptr launch imports fallback δ K
        _ _ _ _ _ _ _ _ _ Haddr Hs with "Ht").
      iIntros "Ht". iModIntro. by iApply (IH with "Ht Hk").
    - iIntros "Ht Hk".
      have Hv : Forall2 has_layout_val [] fn.(f_args).*2 by rewrite Ha.
      iApply (wp_instruction_later choose python ptr launch imports fallback δ K
        _ _ _ _ _ _ _ _ (failure_step _ _ _ _ Hfn Hv) with "Ht").
      iNext. iIntros (q τ Hstep) "Ht".
      destruct (enter_inv _ _ _ _ _ _ Hfn Hl Hstep) as [[-> ->]|(ls & hs & [_ Halloc] & -> & ->)].
      + iModIntro. by iApply (wp_failed_in with "Ht").
      + inversion Halloc; subst. destruct σ. iModIntro. by iApply (IH with "Ht Hk").
  Qed.

  Local Notation body e := (body_run p (inr (Running e))).

  Lemma proceeds_run e σ q τ w err out after :
    proceeds imports w err e σ q τ ->
    body e ((w,σ),err) out after <-> body q ((w,τ),err) out after.
  Proof.
    induction 1 as [|K e σ u ρ next υ Hred Hrest IH|
      K a vs σ v next υ Haddr Hs Hrest IH|
      K a fn σ next υ Hfn Ha Hl Hrest IH]; first done.
    - by rewrite (run_reduction choose python ptr launch imports fallback K
        _ _ _ _ _ _ _ _ Hred).
    - by rewrite (run_service choose python ptr launch imports fallback K
        _ _ _ _ _ _ _ _ _ Haddr Hs).
    - have Hv : Forall2 has_layout_val [] fn.(f_args).*2 by rewrite Ha.
      rewrite (run_instruction choose python ptr launch imports fallback K _ _ _ _ _ _ _ _
        (failure_step _ _ _ _ Hfn Hv)).
      rewrite -IH. split.
      + intros (q & τ & Hstep & Hrun).
        destruct (enter_inv _ _ _ _ _ _ Hfn Hl Hstep) as [[-> ->]|(ls & hs & [_ Halloc] & -> & ->)].
        * exfalso. by eapply allocation_failed_in.
        * inversion Halloc; subst. by destruct σ.
      + intros Hrun. eexists (entry_code fn []), (entry_state σ σ.(st_heap)).
        split; last by destruct σ.
        apply (enter_step _ _ _ _ _ _ Hfn Hl Hv). split; [by rewrite Ha|constructor].
  Qed.
End Calls.
