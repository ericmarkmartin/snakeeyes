From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Errors ExceptionFields.
From SnakeEyes.Palladium Require Import Language Phases PhaseWP PhaseRuns CaptureGraph.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeSpace NativeCapacity.
From SnakeEyes.Examples.Fields Require Import Code.
From SnakeEyes.Examples.CFunctions Require Import UnarySlot UnaryForward UnaryReader.

Definition context_link (client api : addr) (σ : state) :=
  σ.(st_fntbl) !! client = Some (impl_client_context (fn_loc api)) ∧
  σ.(st_fntbl) !! api = None.

Lemma context_stays client api σ τ :
  context_link client api σ -> preserved σ τ -> context_link client api τ.
Proof. intros H [Ht _]. by unfold context_link; rewrite Ht. Qed.

(* The C code only sees the receiver pointer. The designated
   PyException_GetContext import consults the current Python world.
   It neither calls Python __getattribute__ nor changes the indicator.
   All temporary allocation decisions remain those of Caesium. *)
Section Getter.
  Context {W Aux Id : Type}.
  Variable ptr : pointers Id.
  Variable client api : addr.
  Variable model : field_model W Id Id.
  Local Notation context := (stored model (Link ContextLink)).
  Local Notation project := (λ s : (W * Aux) * state,s.1.1).
  Local Notation inspect := (λ m : W * Aux,context m.1).
  Local Notation fn := (impl_client_context (fn_loc api)).
  Definition context_client := unary_reader ptr client api inspect.
  Definition history_at (σ : state) (a : Aux) (s : (W * Aux) * state) :=
    s.1.2 = a ∧ preserved σ s.2.

  Lemma context_runs x w a σ err answer τ :
    context_link client api σ ->
    job_finishes (context_client x) (((w,a),σ),err) answer τ <->
      answer = context w x ∧ ∃ u, unary_change fn (address_of ptr x) σ u ∧
        τ = (((w,a),u),err).
  Proof.
    intros [Hfn Hapi]. exact (unary_finishes ptr client api inspect x _
      (context_forwards api) σ Hfn Hapi (w,a) err answer τ).
  Qed.

  Lemma context_realizes x w a σ err :
    context_link client api σ -> capacity σ 1 ->
    ∃ τ, job_finishes (context_client x) (((w,a),σ),err) (context w x) (((w,a),τ),err)
      ∧ preserved σ τ.
  Proof.
    intros [Hfn Hapi] [b Hfree].
    destruct (fresh_ids σ.(st_heap).(hs_allocs)) as (i & j & Hi & _).
    apply (unary_realizes ptr client api inspect x _ (context_forwards api) σ
      Hfn Hapi (w,a) err i b).
    apply (pointer_room _ _ _ _ _ Hfree Hi (proj1 Hfree)); lia.
  Qed.

  Context `{!invGS Σ, !ghost_varG Σ (machine_state ((W * Aux) * state) Id)}.
  Variable δ : gname.

  Theorem context_reader σ a :
    context_link client api σ ->
    (∀ e, instance (view model) e = e) ->
    reads_field δ project (history_at σ a) model (Link ContextLink) context_client (Σ:=Σ).
  Proof.
    intros Hready Hid x e [[w aux] υ] err Φ [Ha Hp] Hx.
    have -> : x = e by rewrite -(Hid e); symmetry; apply (proj1 (instance_sound _ _ _ _ Hx)).
    destruct (context_stays _ _ _ _ Hready Hp) as [Hfn Hapi].
    iIntros "Ht Hk".
    iApply (unary_reader_wp ptr client api inspect e _ (context_forwards api) υ Hfn Hapi
      δ (w,aux) err with "Ht").
    iIntros (τ Hchange) "Ht". iApply ("Hk" $! ((w,aux),τ) with "[] Ht").
    iPureIntro. split; first done. split; first done.
    by eapply preserved_trans; [exact Hp|eapply unary_preserved;
      [apply (proj1 (context_forwards api))|exact Hchange]].
  Qed.
End Getter.
