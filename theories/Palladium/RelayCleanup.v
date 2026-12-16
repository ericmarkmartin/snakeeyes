From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace RetryOnce.
From SnakeEyes.Iris Require Import Ownership MethodGraph Size.
From SnakeEyes.Palladium Require Import SavedGlobalModel SavedGlobalSupport FrameTrace
  RetryBinding RetryGraph RelayBinding RelayTyping RelayResult.

(* The handler may leave the new target in place, put Relay back, or
   reinstall the behavior that raises. The descriptor commits its edit
   before cleanup gets control. Model the observable cleanup effect as
   one release transition, with both functions still in the graph. *)
Definition relay_cleanup := nat -> binding_state -> binding_state -> Prop.

Lemma replace_binding w u :
  <[11 := Some (put_attribute (global_namespace w) target_key (selected_target u))]>
    (binding_heap w) = binding_heap u.
Proof.
  rewrite /binding_heap insert_insert_eq /global_namespace /put_attribute /= insert_insert_eq.
  done.
Qed.

Section Release.
  Context `{!objectsG Σ nat}.
  Variable γ : object_names.

  Lemma release_binding w u e rs :
    object_store γ (binding_heap w) rs -∗ relay_extra γ w (Some e) ==∗
    object_store γ (binding_heap u) rs ∗ relay_extra γ u None.
  Proof.
    iIntros "Hs [[Hfacts _] Hcaptures]".
    have Htable : object_at (binding_heap w) 11 (global_namespace w) by done.
    have Htarget : live (binding_heap w) (selected_target u).
    { destruct u; [by exists (global_plain [6])|by exists (global_plain [6])|
        by exists (global_plain [])]. }
    iMod (traced_put_attribute _ _ _ _ _ target_key _ Htable Htarget with "[$Hs $Hfacts]")
      as "H". rewrite replace_binding. iDestruct "H" as "[Hs Hfacts]". by iFrame.
  Qed.

  Lemma relay_release (release : relay_cleanup) :
    (∀ e w, ∃ u, release e w u) ->
    ⊢ supports_release release (graph_runtime binding_heap γ id (relay_extra γ)).
  Proof. intros H. apply release_pending; first done. intros e w u rs _. apply release_binding. Qed.
End Release.

Definition retry_choices (release : relay_cleanup) w r :=
  match w with
  | PickAndRaise => ∃ u, release 7 EchoInstalled u ∧ r = relay_answer u
  | _ => r = relay_answer w
  end.

Section Results.
  Variable attempt : effect binding_state nat nat.
  Hypothesis Hattempt : ∀ w, effect_at attempt w (relay_answer w) EchoInstalled.
  Variable release : relay_cleanup.

  Theorem relay_retry_effect w out after :
    retry_once attempt release w out after <->
    retry_choices release w out ∧ after = EchoInstalled.
  Proof.
    destruct w.
    - exact (immediate_at attempt release PickInstalled 2 EchoInstalled
        (Hattempt PickInstalled) out after).
    - split.
      + intros [(x & -> & Hfirst)|(next & (e & mid & Hfirst & Hclear) & Hsecond)].
        * by apply (Hattempt PickAndRaise) in Hfirst as [Hbad _].
        * apply (Hattempt PickAndRaise) in Hfirst as [[= ->] ->].
          apply (Hattempt next) in Hsecond as [-> ->]. split; [by exists next|done].
      + intros [(next & Hclear & ->) ->].
        right. exists next. split; last by apply Hattempt.
        exists 7,EchoInstalled. split; [by apply Hattempt|done].
    - exact (immediate_at attempt release EchoInstalled 3 EchoInstalled
        (Hattempt EchoInstalled) out after).
  Qed.
End Results.

Definition assign_target (target : binding_state) : relay_cleanup := λ _ _ u, u = target.

Example recover_to_echo r : retry_choices discard_indicator PickAndRaise r <-> r = Returned 3.
Proof. rewrite /retry_choices /discard_indicator. split; first by intros (? & -> & ->).
  intros ->. by exists EchoInstalled.
Qed.

Example recover_to_relay r :
  retry_choices (assign_target PickInstalled) PickAndRaise r <-> r = Returned 2.
Proof. rewrite /retry_choices /assign_target. split; first by intros (? & -> & ->).
  intros ->. by exists PickInstalled.
Qed.

Example second_raise_escapes r :
  retry_choices (assign_target PickAndRaise) PickAndRaise r <-> r = Raised 7.
Proof. rewrite /retry_choices /assign_target. split; first by intros (? & -> & ->).
  intros ->. by exists PickAndRaise.
Qed.
