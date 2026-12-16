From Stdlib Require Import List ZArith ssreflect.
From SnakeEyes.Runtime Require Import Result Indexed Construction Capsules Effects EffectTrace.
Import ListNotations.
Local Open Scope Z_scope.

Section Witness.
  Context {W O P E : Type}.
  Variable model : construction_model W O E.
  Variable caps : capsule_model W O P E.
  Variable ptr : O -> P.
  Variable cell callback : P.
  Local Notation arrays := (Construction.arrays model).

  Definition empty_observer (x : O) := Capsule (ptr x) None None None.
  Definition linked_observer (x : O) := Capsule (ptr x) None None (Some cell).
  Definition armed_observer (x : O) := Capsule (ptr x) None (Some callback) (Some cell).

  (* A general setter may defer finalization indefinitely. An observer
     on borrowed storage needs a stronger release protocol. It must see
     the replaced slot, run this destructor and retire this observer
     before control leaves the setter. *)
  Definition observed_release x old y before after :=
    exists mid,
      install model TuplePayload x [Some y] before mid /\
      Indexed.contents arrays TuplePayload mid x = Some [y] /\
      Capsules.contents caps mid old = Some (armed_observer x) /\
      release_item arrays old mid after /\ destroy caps old mid None after.

  Lemma release_order x old y before after :
    observed_release x old y before after ->
    fill model TuplePayload x [Some old] 0 y before [Some y] (Returned tt) after /\
    exists mid last,
      install model TuplePayload x [Some y] before mid /\
      Indexed.contents arrays TuplePayload mid x = Some [y] /\
      effect_at (fun w => array_read arrays [y] w 0) mid (Returned y) mid /\
      invoke_destructor caps callback old None mid last /\
      retire caps old last after /\ Capsules.contents caps after old = None.
  Proof.
    intros (mid & Hinstall & Hrow & Hcaps & Hrelease & c & last & Hold & Hcall & Hretire & Hnone).
    rewrite Hcaps in Hold. injection Hold as <-. split.
    - exact (Filled model TuplePayload x [Some old] 0 y before (Some old) mid after
        eq_refl Hinstall Hrelease).
    - exists mid, last. split; first done. split; first done. split; last by split.
      intros out after'. split.
      + intros Hread. inversion Hread; subst; cbn in *; [by inversion H|discriminate].
      + intros [-> ->]. apply ReadHit. reflexivity.
  Qed.

  (* The context is installed before the first stealing call. The
     destructor is installed using the reference borrowed from that
     slot. Only the second write can invoke the observer. *)
  Inductive observed_fill (x y : O) (w : W) : api_result unit E -> W -> Prop :=
  | ObserverUnavailable e after :
      Capsules.create caps (Some (empty_observer x)) w (Raised e) after ->
      observed_fill x y w (Raised e) after
  | ObserverDelivered old allocated linked installed armed after :
      Capsules.create caps (Some (empty_observer x)) w (Returned old) allocated ->
      update caps (Some old) (SetContext (Some cell)) allocated (Returned tt) linked ->
      fill model TuplePayload x [None] 0 old linked [Some old] (Returned tt) installed ->
      Capsules.contents caps installed old = Some (linked_observer x) ->
      update caps (Some old) (SetDestructor (Some callback)) installed (Returned tt) armed ->
      observed_release x old y armed after ->
      observed_fill x y w (Returned tt) after.
End Witness.
