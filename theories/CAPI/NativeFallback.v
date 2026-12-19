From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants
  CallExecution ParticipantRuns.
From SnakeEyes.Iris Require Import Contract Interop.
From SnakeEyes.Palladium Require Import Language Binding StackWP ParticipantWP StackNative
  ExpressionProduct.
From SnakeEyes.CAPI Require Import NativeMachine.

Section Fallback.
  Context {W Id Frame Native A B : Type}.
  Variable choose : Id -> list Id -> W * state -> destination Frame Native.
  Variable python : participant (W * state) Id Id Frame A B.
  Variable ptr : pointers Id.
  Variable launch : Native -> Id -> list Id -> option runtime_expr.
  Variable imports : addr -> list val -> W -> option Id -> service Id -> W -> Prop.
  Variable fallback : positional (W * state) Id Id.
  Local Notation native := (native_with_fallback ptr launch imports fallback).
  Local Notation p := (mixed choose python native).
  Local Notation m := (stack_semantics p).

  Lemma fallback_run f xs w σ out u :
    enter m OtherEntry f xs (w,σ) out u <-> fallback f xs (w,σ) out u.
  Proof.
    change (body_run p (inr (Missing f xs)) ((w,σ),None) out u <->
      fallback f xs (w,σ) out u).
    rewrite (unfold_native choose python native). split.
    - intros (op & v & H & Hrest). inversion H; subst; last done. by destruct Hrest as [-> ->].
    - intros H. exists (Respond out),u. split; last done. by apply Unavailable.
  Qed.

  Context `{!invGS Σ, !ghost_varG Σ (machine_state (W*state) Id)}.
  Variable δ : gname.
  Variable runtime : W * state -> option Id -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Local Notation shared := (physical δ runtime).

  Lemma wp_fallback :
    body_spec m shared hold OtherEntry (external_entry fallback δ) -∗
    body_spec m shared hold OtherEntry (stack_body p δ OtherEntry).
  Proof.
    iIntros "#Hext !>" (f xs w Hsel) "Hf Hxs Hr".
    iDestruct ("Hext" $! f xs w with "[//] Hf Hxs Hr") as ([u σ]) "(Ht & %Hen & Hnext)".
    iIntros (ks Φ) "Hreturn".
    iApply (wp_native_step choose python native δ (Missing f xs) ks ((u,σ),None) with "Ht").
    { destruct Hen as (out & u' & H). exists (Respond out),u'. by apply Unavailable. }
    iIntros (op after Hmove) "Ht".
    inversion Hmove; subst; last done. iMod ("Hnext" with "[%] Ht") as "H"; first done.
    iModIntro. by iApply "Hreturn".
  Qed.
End Fallback.

Section Missing.
  Context {W Id Frame Native A B : Type}.
  Variable choose : Id -> list Id -> W * state -> destination Frame Native.
  Variable python : participant (W * state) Id Id Frame A B.
  Variable ptr : pointers Id.
  Variable launch : Native -> Id -> list Id -> option runtime_expr.
  Variable imports : addr -> list val -> W -> option Id -> service Id -> W -> Prop.
  Variable fallback : positional W Id Id.
  Local Notation native := (caesium_participant ptr launch imports fallback).
  Local Notation p := (mixed choose python native).
  Local Notation m := (stack_semantics p).
  Local Notation act := (λ f xs, extend_effect (S:=state) (fallback f xs)).

  Lemma unavailable_run f xs w σ out u τ :
    enter m OtherEntry f xs (w,σ) out (u,τ) <->
    fallback f xs w out u ∧ τ = σ.
  Proof. exact (fallback_run choose python ptr launch imports (keep_state fallback)
    f xs w σ out (u,τ)). Qed.

  Context `{!invGS Σ, !ghost_varG Σ (machine_state (W*state) Id)}.
  Variable δ : gname.
  Variable runtime : W * state -> option Id -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Local Notation shared := (physical δ runtime).

  Lemma wp_unavailable :
    body_spec m shared hold OtherEntry (external_entry act δ) -∗
    body_spec m shared hold OtherEntry (stack_body p δ OtherEntry).
  Proof. exact (wp_fallback choose python ptr launch imports (keep_state fallback)
    δ runtime hold). Qed.
End Missing.
