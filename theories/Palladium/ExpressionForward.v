From Stdlib Require Import String.
From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Interop.
From SnakeEyes.Iris Require Import Contract Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Execution Binding SequentialWP
  Expression ExpressionMachine ExpressionEffects ExpressionOwnership ExpressionBoundary
  ExpressionInterop ExpressionWP ExpressionFrame ExpressionEntry ExpressionBody ExpressionCallWP.

Section Guard.
  Context {W : Type} `{Countable Id, !objectsG Σ Id, !invGS Σ,
    !ghost_varG Σ (machine_state W Id)}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Variable γ : object_names.
  Variable δ : gname.
  Variable heap : W -> object_heap Id.
  Variable policy : root_policy Σ W Id.
  Variable post : expression_result Id -> W -> Prop.
  Local Notation machine := (expression_sequence api table inputs).
  Local Notation token := (machine_token (W := W) (Id := Id) δ).
  Local Notation frame := (protected_frame γ heap policy).
  Local Notation active := (active_roots table inputs).
  Local Notation final := (expression_post table inputs γ δ heap policy post).
  Local Notation run_program stack code := (sequential_wp machine δ (Evaluating stack code) final).

  Lemma wp_local_later stack i code w v :
    inputs !! i = Some v ->
    token (w,None) -∗ frame (active stack) w None -∗
    ▷ (token (w,None) -∗ frame (active (v :: stack)) w None -∗ run_program (v :: stack) code) -∗
    run_program stack (ReadLocal i :: code).
  Proof.
    iIntros (Hi) "Ht Hframe Hnext".
    have Ha : effect_at (instruction_effect api table inputs (ReadLocal i) stack) w (Returned v) w.
    { change (effect_at (E := Id) (option_effect (inputs !! i)) w (Returned v) w).
      rewrite Hi. by intros. }
    iApply (wp_instruction_later with "[] Ht Hframe").
    - by iApply (supports_input γ heap policy table inputs stack w i v Hi).
    - iNext. iSplit.
      + iIntros (u after Hu). apply Ha in Hu as [[= ->] ->]. done.
      + iIntros (e after He). by apply Ha in He as [Hbad _].
  Qed.
End Guard.

Local Open Scope string_scope.
Definition forward_body {Id} (code : Id) :=
  Body code ["g"] (Pools [] []) (Expr.Return (Expr.Call (Expr.Local "g") [])).

Example lower_forward {Id} (code x : Id) :
  lower_frame (forward_body code) [x] = Some [ReadLocal 0; InvokeObject 0].
Proof. reflexivity. Qed.

(* def forward(g): return g()
   The only call hypothesis is guarded. Reading g takes the real
   machine step that makes it available. The callback may raise or
   return an alias, and either exit may change the world. *)
Section Forward.
  Context {W Frame Native : Type} `{Countable Id, !objectsG Σ Id, !invGS Σ,
    !ghost_varG Σ (machine_state W Id)}.
  Variable api : expression_runtime W Id.
  Variable code : Id.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable m : call_semantics W Id Id Frame Native.
  Variable key : Frame.
  Local Notation target := (PythonFrame (Native := Native) key).
  Local Notation hold := (root γ).
  Local Notation core := (graph_runtime heap γ id extra).
  Local Notation state δ := (physical δ core).
  Local Notation body := (forward_body code).
  Local Notation table := (body_pool body).
  Local Notation policy := (private_roots extra).
  Hypothesis linked : call_object api = call m.
  Hypothesis forwards : unary_entry m target (relay m).
  Hypothesis available : ∀ f x w, resolve m f [x] w = target -> live (heap w) code.

  Theorem guarded_forward_linked δ entry :
    (∀ f x w, resolve m f [x] w = target ->
      ∀ Φ, run entry (x,[]) Φ -∗ run (call_entry m δ) (x,[]) Φ) ->
    ▷ call_spec m (state δ) hold entry -∗
    body_spec m (state δ) hold target (frame_entry api body δ).
  Proof.
    iIntros (Htransfer) "#Hcall". iApply frame_body_wp.
    iIntros "!>" (f xs w Hsel) "Hf Hargs Hcore".
    destruct (forwards _ _ _ Hsel) as (x & -> & Haction).
    iFrame "Hf Hargs Hcore".
    iExists [ReadLocal 0; InvokeObject 0]. iSplit.
    { iPureIntro. split; first apply lower_forward. constructor; [by eapply available|constructor]. }
    iIntros "Ht Hframe".
    iApply (wp_local_later api table (body_inputs [x]) γ δ heap policy _ [] 0 _ w
      (ObjectValue x) eq_refl with "Ht Hframe").
    iNext. iIntros "Ht Hframe".
    iApply (wp_invoke_linked api table (body_inputs [x]) γ δ heap extra _ m linked entry x [] [] [] w
      (Htransfer f x w Hsel)
      with "Hcall Ht Hframe").
    iNext. iSplit.
    - iIntros (v after Hrun) "Ht Hframe". iApply (wp_result with "Ht Hframe").
      exists (Returned v). split; first done. by apply Haction.
    - iIntros (e after Hrun). iPureIntro. exists (Raised e). split; first done. by apply Haction.
  Qed.

  Corollary guarded_forward δ :
    ▷ call_spec m (state δ) hold (call_entry m δ) -∗
    body_spec m (state δ) hold target (frame_entry api body δ).
  Proof. apply guarded_forward_linked. iIntros (f x w Hsel Φ) "$". Qed.
End Forward.
