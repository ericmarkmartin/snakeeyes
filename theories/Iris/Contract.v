From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Dispatch.

(* A binding interprets a call at one entry point. Arguments may include
   handles, but Result is a logical result, independent of its ABI encoding.
   The binding proves the ordinary Iris consequence rule for its WP. *)
Record binding (Σ : gFunctors) (Argument Result : Type) := Binding {
  run : Argument -> (Result -> iProp Σ) -> iProp Σ;
  run_wand : forall arg Φ Ψ,
    run arg Φ -∗ (∀ result, Φ result -∗ Ψ result) -∗ run arg Ψ
}.
Arguments run {Σ Argument Result} _.
Arguments run_wand {Σ Argument Result} _.

Definition pending_error {R E} (out : api_result R E) : option E :=
  match out with Returned _ => None | Raised e => Some e end.

Section Contract.
  Context {Σ : gFunctors} {W O H R E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Local Notation result := (api_result R E).
  Local Notation operation := (binding Σ H result).
  Implicit Types (action : O -> W -> result -> W -> Prop).

  (* The state is transferred to the callee while it runs. The client
     recovers the receiver at the resulting world, not a copy of its
     pre-call state. Only the result determines the pending error. *)
  Definition unary_post action p obj w (out : result) : iProp Σ :=
    (∃ after, ⌜action obj w out after⌝ ∗ receiver p obj ∗
              runtime after (pending_error out))%I.

  Definition unary_spec action (api : operation) : iProp Σ :=
    (□ ∀ p obj w, receiver p obj -∗ runtime w None -∗
       run api p (unary_post action p obj w))%I.

  Lemma run_unary action api p obj w (Φ : result -> iProp Σ) :
    unary_spec action api -∗ receiver p obj -∗ runtime w None -∗
    (∀ out after, ⌜action obj w out after⌝ -∗ receiver p obj -∗
       runtime after (pending_error out) -∗ Φ out) -∗
    run api p Φ.
  Proof.
    iIntros "#Hapi Hp Hw Hk". iApply (run_wand with "(Hapi Hp Hw)").
    iIntros (out) "Hpost". iDestruct "Hpost" as (after) "(Ha & Hp & Hw)".
    iApply ("Hk" with "Ha Hp Hw").
  Qed.

  Lemma run_unary_known action api p obj w out after :
    (forall r w', action obj w r w' -> r = out /\ w' = after) ->
    unary_spec action api -∗ receiver p obj -∗ runtime w None -∗
    run api p (λ r, ⌜r = out⌝ ∗ receiver p obj ∗ runtime after (pending_error out))%I.
  Proof.
    iIntros (Hknown) "Hapi Hp Hw".
    iApply (run_unary with "Hapi Hp Hw"). iIntros (r w' Hr) "Hp Hw".
    destruct (Hknown r w' Hr) as [-> ->]. by iFrame.
  Qed.

  Context {Slot : Type}.
  Variable lookup : W -> O -> option Slot.
  Variable missing : O -> W -> E -> W -> Prop.
  Variable invoke : Slot -> O -> W -> result -> W -> Prop.
  Variable handlers : Slot -> operation.
  Variable fallback : operation.

  Definition missing_action obj w (out : result) after :=
    exists e, out = Raised e /\ missing obj w e after.

  Definition selected_handler w obj :=
    match lookup w obj with Some s => handlers s | None => fallback end.

  (* Slot handlers can have a restricted domain. For example, the built-in
     tuple length operation needs a tuple receiver. Only demand a handler's
     contract where the runtime would actually dispatch to that handler. *)
  Definition selected_spec (choice : option Slot) action (entry : operation) : iProp Σ :=
    (□ ∀ p obj w, ⌜lookup w obj = choice⌝ -∗ receiver p obj -∗ runtime w None -∗
       run entry p (unary_post action p obj w))%I.

  Lemma select_unary choice action entry :
    unary_spec action entry -∗ selected_spec choice action entry.
  Proof.
    iIntros "#Hentry !>" (p obj w _) "Hp Hw". iApply ("Hentry" with "Hp Hw").
  Qed.

  (* An implementation that only selects and forwards can use this rule.
     The continuation gives the selected handler exclusive access to the
     runtime resource. Its invocation relation can include nested calls. *)
  Definition forwards_to_handler (entry : operation) : iProp Σ :=
    (□ ∀ p obj w Φ, receiver p obj -∗ runtime w None -∗
       (receiver p obj -∗ runtime w None -∗ run (selected_handler w obj) p Φ) -∗
       run entry p Φ)%I.

  Lemma implement_dispatch entry :
    forwards_to_handler entry -∗
    (□ ∀ s, selected_spec (Some s) (invoke s) (handlers s)) -∗
    selected_spec None missing_action fallback -∗
    unary_spec (slot_call lookup missing invoke) entry.
  Proof.
    iIntros "#Hentry #Hhandlers #Hfallback !>" (p obj w) "Hp Hw".
    iApply ("Hentry" with "Hp Hw"). iIntros "Hp Hw".
    rewrite /selected_handler. destruct (lookup w obj) as [s|] eqn:Hlookup.
    - iApply (run_wand with "(Hhandlers [//] Hp Hw)").
      iIntros (out) "H". iDestruct "H" as (after Hout) "[Hp Hw]".
      iExists after. iFrame. iPureIntro. eapply Dispatch; eassumption.
    - iApply (run_wand with "(Hfallback [//] Hp Hw)").
      iIntros (out) "H". iDestruct "H" as (after Hout) "[Hp Hw]".
      destruct Hout as (e & -> & He). iExists after. iFrame.
      iPureIntro. apply Missing; assumption.
  Qed.
End Contract.
