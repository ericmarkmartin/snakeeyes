From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants CallExecution.
From SnakeEyes.Palladium Require Import Language Execution StackWP.
From SnakeEyes.CAPI Require Import NativeMachine NativeRuns NativeSteps NativeStart
  NativeLocals NativeLocalsWP.

(* Compose instruction sequences with calls whose argument and
   local allocations are nondeterministic. Safety covers every
   possible choice, including the allocation failure loop. To
   construct a finite run, select a legal frame with enough space
   for the remaining calls. Both uses share the same body proof. *)
Section Path.
  Context {W Id : Type}.
  Variable imports : addr -> list val -> W -> option Id -> service Id -> W -> Prop.
  Variable w : W.
  Variable err : option Id.
  Variable finite : bool.
  Variable done_at : runtime_expr -> state -> Prop.

  Inductive follows : runtime_expr -> state -> Prop :=
  | Finish e σ : done_at e σ -> follows e σ
  | Advance e σ q τ :
      proceeds imports w err e σ q τ -> follows q τ -> follows e σ
  | Allocate K a fn vs σ (room : heap_state -> Prop) :
      σ.(st_fntbl) !! a = Some fn -> Forall2 has_layout_val vs fn.(f_args).*2 ->
      (finite = true -> ∃ args locals hs, frame_storage fn vs σ args locals hs ∧ room hs) ->
      (∀ args locals hs, frame_storage fn vs σ args locals hs -> (finite = true -> room hs) ->
        follows (plug K (start (installed fn args locals))) (entry_state σ hs)) ->
      follows (plug K (invoke_c a vs)) σ.
End Path.

Lemma follows_bind {W Id} imports (w : W) (err : option Id) finite P Q e σ :
  follows imports w err finite P e σ ->
  (∀ q τ, P q τ -> follows imports w err finite Q q τ) ->
  follows imports w err finite Q e σ.
Proof.
  induction 1 as [e σ H|e σ q τ H _ IH|K a fn vs σ room Hfn Hv Hspace _ IH]; intros Hk.
  - by apply Hk.
  - eapply Advance; [exact H|by apply IH].
  - eapply Allocate; [exact Hfn|done|exact Hspace|]. intros args locals h Hstore Hroom.
    by apply IH.
Qed.

Section Uses.
  Context {W Id Frame Native A B : Type}.
  Variable choose : Id -> list Id -> W * state -> destination Frame Native.
  Variable python : participant (W * state) Id Id Frame A B.
  Variable ptr : pointers Id.
  Variable launch : Native -> Id -> list Id -> option runtime_expr.
  Variable imports : addr -> list val -> W -> option Id -> service Id -> W -> Prop.
  Variable fallback : positional (W * state) Id Id.
  Local Notation native := (native_with_fallback ptr launch imports fallback).
  Local Notation p := (mixed choose python native).
  Local Notation body e := (body_run p (inr (Running e))).
  Variable w : W.
  Variable err : option Id.
  Variable P : runtime_expr -> state -> Prop.

  Lemma follows_run e σ :
    follows imports w err true P e σ ->
    ∃ q τ, P q τ ∧ ∀ out after, body q ((w,τ),err) out after -> body e ((w,σ),err) out after.
  Proof.
    induction 1 as [e σ H|e σ q τ H _ IH|K a fn vs σ room Hfn Hv Hspace _ IH].
    - by exists e,σ.
    - destruct IH as (u & υ & Hp & Hnext). exists u,υ. split; first done.
      intros out after Hr. apply (proceeds_run choose python ptr launch imports fallback
        _ _ _ _ _ _ _ _ H). by apply Hnext.
    - destruct (Hspace eq_refl) as (args & locals & hs & Hs & Hroom).
      destruct (IH args locals hs Hs (λ _, Hroom)) as (u & υ & Hp & Hnext).
      exists u,υ. split; first done. intros out after Hr.
      apply (enter_frame_run choose python ptr launch imports fallback K
        _ _ _ _ _ _ _ _ _ _ _ Hfn Hv Hs). by apply Hnext.
  Qed.

  Context `{!invGS Σ, !ghost_varG Σ (machine_state (W*state) Id)}.
  Variable δ : gname.
  Local Notation wp := (stack_wp p δ).
  Local Notation run e ks := (wp (Executing (inr (Running e)) ks)).
  Local Notation token := (machine_token (W:=W*state) (Id:=Id) δ).
  Implicit Types (Φ : api_result Id Id -> iProp Σ).

  Lemma wp_follows e σ ks Φ :
    follows imports w err false P e σ ->
    token ((w,σ),err) -∗
    (∀ q τ, ⌜P q τ⌝ -∗ token ((w,τ),err) -∗ run q ks Φ) -∗ run e ks Φ.
  Proof.
    induction 1 as [e σ H|e σ q τ H _ IH|K a fn vs σ room Hfn Hv Hspace _ IH];
      iIntros "Ht Hk".
    - by iApply ("Hk" with "[//] Ht").
    - iApply (wp_proceeds choose python ptr launch imports fallback δ
        _ _ _ _ _ _ _ _ H with "Ht").
      iIntros "Ht". by iApply (IH with "Ht Hk").
    - iApply (wp_enter_frame choose python ptr launch imports fallback δ K
        _ _ _ _ _ _ _ _ Hfn Hv with "Ht").
      iIntros (args locals h Hs) "Ht".
      iApply (IH args locals h Hs with "Ht Hk"). discriminate.
  Qed.
End Uses.
