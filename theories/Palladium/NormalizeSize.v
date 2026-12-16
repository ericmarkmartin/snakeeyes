From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Length.
From SnakeEyes.Iris Require Import Contract Ownership Publication Size.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionFrame
  ScalarClosure ScalarService ScalarDispatch TransitionDispatch NormalizeScalar.

(* The client's chosen length relation need not mention Palladium.
   Only the implementation proof sees the supplied expression bodies
   and their immutable captured arguments. *)
Section Size.
  Context `{EqDecision Name} {W Slot : Type} `{Countable Id, !objectsG Σ Id,
    !ghost_varG Σ (machine_state W Id)}.
  Variable api : expression_runtime W Id.
  Variable max : Z.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable lookup : W -> Id -> option Slot.
  Variable missing : Id -> W -> Id -> W -> Prop.
  Variable bodies : Slot -> expression_body Name Id.
  Variable captures : Slot -> list Id.
  Local Notation source s := (expression_slot (bodies s) (captures s)).
  Local Notation target s := (normalized_slot (bodies s) (captures s)).
  Local Notation runtime := (graph_runtime heap γ id extra).
  Local Notation handle := (logical_handle (root γ)).
  Local Notation scalar := (length_value max).
  Local Notation ready := (scalar_ready api max γ heap extra).
  Local Notation method := (scalar_method api max).
  Local Notation generated := (λ s, method (target s)).
  Local Notation measure := (length_call max lookup missing generated).
  Variable invoke : Slot -> Id -> effect W scalar Id.

  Theorem normalized_size_spec δ :
    (∀ s x w, lookup w x = Some s -> ready (source s) x w) ->
    (∀ s x w r t, lookup w x = Some s ->
      method (source s) x w r t -> invoke s x w r t) ->
    transition_selected runtime (root γ) lookup None (missing_action (R:=scalar) missing) ->
    ⊢ generic_size_spec max lookup missing invoke
      (physical δ runtime) handle (transition_binding δ measure).
  Proof.
    intros Hready Hspec Hmissing.
    iPoseProof (size_from_slots γ heap extra max lookup missing generated δ
      (λ s, scalar_selected γ heap extra max lookup api (target s) s
        (λ x w H, normalized_scalar_ready _ _ _ _ _ _ _ _ _ (Hready s x w H)))
      Hmissing) as "#Hgenerated".
    iIntros "!>" (p x w) "Hx Hw". iApply (run_unary with "Hgenerated Hx Hw").
    iIntros (out after Hrun) "Hx Hw". iExists after. iFrame. iPureIntro.
    destruct Hrun as [e t Hnone Herr|s r t Hslot Hstep].
    - by apply Missing.
    - eapply Dispatch; first exact Hslot. apply Hspec; first done.
      by apply (normalized_scalar_method _ _ _ _ _ _ _ _ _ _ _ (Hready s x w Hslot)).
  Qed.
End Size.
