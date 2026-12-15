From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Effects Reference Observation.

(* The key need not be an object. It can be a byte sequence whose
   storage is returned to the caller after converting it to a name. *)
Section Keyed.
  Context {Σ : gFunctors} {W O E H K P : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable key : P -> K -> iProp Σ.
  Variable valid : W -> O -> K -> Prop.

  Definition keyed_spec {R} (action : O -> K -> effect W R E)
      (entry : binding Σ (H * P) (api_result R E)) : iProp Σ :=
    (□ ∀ p q x k w, ⌜valid w x k⌝ -∗ receiver p x -∗ key q k -∗ runtime w None -∗
      run_effect runtime entry (p,q) (action x k) w (λ _ _, receiver p x ∗ key q k))%I.

  Definition assign_spec (action : O -> K -> O -> effect W unit E)
      (entry : binding Σ (H * P * H) (api_result unit E)) : iProp Σ :=
    (□ ∀ p q r x k y w, ⌜valid w x k⌝ -∗ receiver p x -∗ key q k -∗
      receiver r y -∗ runtime w None -∗
      run_effect runtime entry (p,q,r) (action x k y) w
        (λ _ _, receiver p x ∗ key q k ∗ receiver r y))%I.

  (* A lookup may run a descriptor, hash a key, or release a temporary
     value. Its borrowed result must be live in the resulting world. *)
  Definition borrow_spec {V} (denotes : V -> option H -> Prop)
      (live : W -> O -> Prop) (address : W -> O -> H)
      (action : O -> K -> effect W (option O) E) (entry : binding Σ (H * P) V) :=
    observation_spec runtime (λ h a, receiver h.1 a.1 ∗ key h.2 a.2)%I
      (λ w a, valid w a.1 a.2) (λ a, action a.1 a.2)
      (λ w out, current_borrow denotes live address w (encode_result id None out).1) entry.

  Context {R : Type}.
  Variable action : O -> K -> effect W R E.

  Lemma run_keyed entry p q x k w Φ :
    valid w x k -> keyed_spec action entry -∗ receiver p x -∗ key q k -∗ runtime w None -∗
    (∀ out after, ⌜action x k w out after⌝ -∗ receiver p x -∗ key q k -∗
      runtime after (pending out) -∗ Φ out) -∗ run entry (p,q) Φ.
  Proof.
    iIntros (Hvalid) "#Hapi Hp Hq Hw Hk".
    iApply (run_wand with "(Hapi [//] Hp Hq Hw)"). iIntros (out) "H".
    iDestruct "H" as (after Hstep) "[[Hp Hq] Hw]". by iApply ("Hk" with "[//] Hp Hq Hw").
  Qed.

  Lemma run_keyed_success entry p q x k w :
    valid w x k -> (∀ out after, action x k w out after -> ∃ r, out = Returned r) ->
    keyed_spec action entry -∗ receiver p x -∗ key q k -∗ runtime w None -∗
    run entry (p,q) (λ out, receiver p x ∗ key q k ∗
      ∃ r after, ⌜out = Returned r ∧ action x k w out after⌝ ∗ runtime after None)%I.
  Proof.
    iIntros (Hvalid Hsuccess) "Hapi Hp Hq Hw".
    iApply (run_keyed entry p q x k w _ Hvalid with "Hapi Hp Hq Hw").
    iIntros (out after Hout) "$ $ Hw". destruct (Hsuccess _ _ Hout) as [r ->].
    iExists r, after. by iFrame.
  Qed.
End Keyed.
