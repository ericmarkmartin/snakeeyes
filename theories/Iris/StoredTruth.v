From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Length Truth.
From SnakeEyes.Iris Require Import Contract Effects Publication Realization RealizeEffects
  StoredDispatch Truth.

(* A choice of a truth method can be read from the same store that
   gives access to the methods. Test the returned length for zero
   only on success. An exception skips that conversion. *)
Section Dispatch.
  Context {Σ : gFunctors} {W O Slot E : Type} {m : Z}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable slots : W -> O -> option Slot * option Slot.
  Local Notation boolean := (api_result bool E).
  Local Notation length := (api_result (length_value m) E).
  Local Notation result := (binding Σ O boolean).
  Variable bool_handlers : Slot -> result.
  Variable len_handlers : Slot -> binding Σ O length.

  Definition positive (n : length_value m) := negb (Z.eqb (length_Z n) 0).
  Definition fallback : result := pure_binding (λ _, true).
  Definition branch tag : result :=
    match tag with
    | BoolSlot s => bool_handlers s
    | LengthSlot s => chain_binding (len_handlers s) (pure_binding positive)
    | DefaultTrue => fallback
    end.

  Definition dispatch := StoredDispatch.dispatch runtime (truth_choice slots) branch fallback.

  Lemma realize_dispatch :
    (forall s, realizable (bool_handlers s)) ->
    (forall s, realizable (len_handlers s)) -> realizable dispatch.
  Proof.
    intros Hbool Hlen. refine (StoredDispatch.realize_dispatch runtime (truth_choice slots)
      branch fallback _ (realize_pure _)).
    intros [s|s|].
    - exact (Hbool s).
    - apply realize_chain; first apply Hlen. apply realize_pure.
    - apply realize_pure.
  Qed.

  Variable hold : O -> iProp Σ.
  Local Notation loan := (logical_handle hold).
  Variable invoke_bool : Slot -> O -> W -> boolean -> W -> Prop.
  Variable invoke_len : Slot -> O -> W -> length -> W -> Prop.

  Lemma forward :
    ⊢ forwards_truth slots runtime loan bool_handlers len_handlers dispatch.
  Proof.
    iIntros "!>" (p x w Φ) "[-> Hx] Hw Hk".
    iApply (StoredDispatch.run_dispatch runtime (truth_choice slots) branch fallback w x
      with "Hw"). iIntros "Hw".
    iPoseProof ("Hk" with "[Hx] Hw") as "H"; first by iFrame.
    rewrite /selected_handler /truth_choice /truth_handler.
    destruct (select_truth (slots w x)) as [s|s|]; try done.
    iApply (run_wand (len_handlers s) with "H"). by iIntros ([n|e]) "H".
  Qed.

  Lemma contract :
    (□ ∀ s, selected_spec runtime loan (truth_choice slots)
      (Some (BoolSlot s)) (invoke_bool s) (bool_handlers s)) -∗
    (□ ∀ s, selected_spec runtime loan (truth_choice slots)
      (Some (LengthSlot s)) (invoke_len s) (len_handlers s)) -∗
    generic_truth_spec slots invoke_bool invoke_len runtime loan dispatch.
  Proof.
    iIntros "Hbool Hlen".
    iApply (implement_truth slots invoke_bool invoke_len runtime loan bool_handlers len_handlers
      dispatch with "[] Hbool Hlen"). iApply forward.
  Qed.
End Dispatch.
