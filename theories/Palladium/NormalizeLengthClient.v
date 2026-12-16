From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Length Boxing.
From SnakeEyes.Iris Require Import Contract Effects Methods Size Boxing.
From SnakeEyes.Palladium Require Import Expression ExpressionEffects ScalarClosure ScalarObservation
  SavedGlobalModel BoxedModel NormalizeLength NormalizeLengthService.

Definition field_boxed_reply mode w :=
  match field_reply mode w with Returned n => constructed n | Raised e => Raised e end.

Lemma field_observed mode w :
  effect_at (observed_scalar (public_size mode 2)) w
    (scalar_exit (field_reply mode w)) EchoInstalled.
Proof.
  eapply selected_observed with (s:=tt); first done. apply observed_scalar_iff. split.
  - exists (field_reply mode w). done.
  - intros r t [Hnum ->]. by apply field_number_iff in Hnum.
Qed.

Theorem field_boxed_at mode w :
  effect_at (boxed_size cached_ints (public_size mode) 2) w
    (field_boxed_reply mode w) EchoInstalled.
Proof.
  intros r t. rewrite (box_observed _ _ _ _ _ _ _ _ (field_observed mode w)).
  unfold field_boxed_reply. destruct (field_reply mode w) as [n|e]; last done.
  exact (cached_at n EchoInstalled r t).
Qed.

(* Clients need no instruction, heap-layout or stack assumption.
   Match an arbitrary handle representation to the same receiver 2. *)
Section Client.
  Context {Σ : gFunctors} {Handle : Type}.
  Variable mode : length_mode.
  Variable runtime : binding_state -> option nat -> iProp Σ.
  Variable receiver : Handle -> nat -> iProp Σ.
  Variable hold : nat -> iProp Σ.

  Lemma read_numeric_field entry p w :
    generic_size_spec 1000 field_lookup field_missing (field_handler mode)
      runtime receiver entry -∗
    receiver p 2 -∗ runtime w None -∗
    run entry p (λ r, ⌜field_number r = field_number (field_reply mode w)⌝ ∗
      receiver p 2 ∗ runtime EchoInstalled (pending r))%I.
  Proof.
    iIntros "Hsize Hp Hw". iApply (run_unary with "Hsize Hp Hw").
    iIntros (r t Hr) "Hp Hw".
    destruct (known_slot (lookup:=field_lookup) (s:=tt) (o:=2) (w:=w) eq_refl Hr) as [Hnumber ->].
    by iFrame.
  Qed.

  Lemma read_boxed_field entry p w :
    boxed_size_spec cached_ints runtime hold receiver (public_size mode) entry -∗
    receiver p 2 -∗ runtime w None -∗
    run entry p (λ r, ⌜r = field_boxed_reply mode w⌝ ∗ receiver p 2 ∗
      success_refs hold r ∗ runtime EchoInstalled (pending r))%I.
  Proof.
    iIntros "#Hboxed Hp Hw". iApply (run_wand with "(Hboxed Hp Hw)").
    iIntros (out) "H". iDestruct "H" as (after Hr) "[[Hp Hresult] Hw]".
    apply (field_boxed_at mode w) in Hr as [-> ->]. by iFrame.
  Qed.
End Client.

Example descriptor_raises mode :
  size_call 1000 field_lookup field_missing (generated_handler mode)
    2 PickAndRaise (-1) (Some 7) EchoInstalled ∧
  effect_at (boxed_size cached_ints (public_size mode) 2) PickAndRaise
    (Raised 7) EchoInstalled.
Proof. split; [by apply generated_encoding|apply field_boxed_at]. Qed.

Example measurement_raises :
  size_call 1000 field_lookup field_missing (generated_handler BadSize)
    2 PickInstalled (-1) (Some 18) EchoInstalled ∧
  effect_at (boxed_size cached_ints (public_size BadSize) 2) PickInstalled
    (Raised 18) EchoInstalled.
Proof. split; [by apply generated_encoding|apply field_boxed_at]. Qed.

Example constructor_raises :
  size_call 1000 field_lookup field_missing (generated_handler OutOfMemory)
    2 PickInstalled 300 None EchoInstalled ∧
  effect_at (boxed_size cached_ints (public_size OutOfMemory) 2) PickInstalled
    (Raised 19) EchoInstalled.
Proof. split; [by apply generated_encoding|apply field_boxed_at]. Qed.

Example constructor_succeeds :
  size_call 1000 field_lookup field_missing (generated_handler CacheHit)
    2 PickInstalled 7 None EchoInstalled ∧
  effect_at (boxed_size cached_ints (public_size CacheHit) 2) PickInstalled
    (Returned 17) EchoInstalled.
Proof. split; [by apply generated_encoding|apply field_boxed_at]. Qed.
