From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace.
From SnakeEyes.Iris Require Import Contract Effects Methods ItemCalls.

(* A client that lends its first result back as the second key.
   Return the saved result too, so callers can discharge its root
   explicitly even if a later call raises. *)
Section Client.
  Context {Σ : gFunctors} {W X K E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : X -> iProp Σ.
  Variable hold : K -> iProp Σ.
  Variable action : X -> K -> effect W K E.
  Variable read : binding Σ (X * K) (api_result K E).
  Local Notation spec := (item_call_spec runtime receiver hold hold action read).
  Local Notation pair := (option K * api_result K E)%type.

  Definition use_result : binding Σ (X * K) pair.
  Proof.
    refine {| run := λ input Φ, run read input (λ first,
      match first with
      | Raised e => Φ (None,Raised e)
      | Returned y => run read (input.1,y) (λ next, Φ (Some y,next))
      end) |}.
    iIntros (input Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros ([y|e]) "H"; last by iApply "Hk".
    iApply (run_wand with "H"). iIntros (r) "H". by iApply "Hk".
  Defined.

  Theorem use_returned x k w y v out u :
    effect_at (action x k) w (Returned y) v ->
    effect_at (action x y) v out u ->
    spec -∗ receiver x -∗ hold k -∗ runtime w None -∗
    run use_result (x,k) (λ p, ⌜p = (Some y,out)⌝ ∗ receiver x ∗ hold k ∗
      hold y ∗ success_refs hold out ∗ runtime u (pending out)).
  Proof.
    iIntros (Hfirst Hnext) "#H Hx Hk Hw".
    iApply (run_wand read with "(H Hx Hk Hw)"). iIntros (r) "Hr".
    iDestruct "Hr" as (mid Hr) "((Hx & Hk & Hy) & Hmid)".
    apply Hfirst in Hr as [-> ->].
    iApply (run_wand read with "(H Hx Hy Hmid)"). iIntros (s) "Hs".
    iDestruct "Hs" as (after Hs) "((Hx & Hy & Ho) & Hafter)".
    apply Hnext in Hs as [-> ->]. by iFrame.
  Qed.

  Theorem use_failed x k w e u :
    effect_at (action x k) w (Raised e) u ->
    spec -∗ receiver x -∗ hold k -∗ runtime w None -∗
    run use_result (x,k) (λ p, ⌜p = (None,Raised e)⌝ ∗ receiver x ∗ hold k ∗ runtime u (Some e)).
  Proof.
    iIntros (Hfirst) "#H Hx Hk Hw".
    iApply (run_wand read with "(H Hx Hk Hw)"). iIntros (r) "Hr".
    iDestruct "Hr" as (after Hr) "((Hx & Hk & _) & Hafter)".
    apply Hfirst in Hr as [-> ->]. by iFrame.
  Qed.
End Client.
