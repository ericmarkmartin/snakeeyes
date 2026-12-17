From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Attributes Lookup
  FilteredLookup BuiltinGetattr.
From SnakeEyes.Palladium Require Import SavedGlobalModel GetattrModel.

Import AttrSite.

Module AttrDefault.
  Inductive field := PresentField | AbsentField | NonString.
  Definition key field :=
    match field with PresentField => 13 | AbsentField => 12 | NonString => 2 end.
  Definition answer field d :=
    match field with
    | PresentField => Returned 2
    | AbsentField => Returned d
    | NonString => Raised 6
    end.

  Lemma absent_at w : effect_at (get model Attribute 2 12) w (Raised 7) w.
  Proof.
    have Hmissing : read_route_at switch_attributes w 2 target_key = MissingAttribute by done.
    intros r t. change (generic_get switch_attributes 2 12 w r t <-> r = Raised 7 ∧ t = w).
    have Hplain : plain_name switch_attributes w 2 12 = Some target_key by done.
    rewrite /generic_get Hplain Hmissing.
    split; first by intros (e & -> & -> & ->).
    by intros [-> ->]; exists 7.
  Qed.

  Lemma lookup_at field d :
    effect_at (with_default model 2 (key field) d)
      EchoInstalled (answer field d) EchoInstalled.
  Proof.
    destruct field.
    - unfold with_default. eapply chain_success_at.
      + eapply optional_slot_found; first done. exact (trigger_at EchoInstalled).
      + by intros.
    - eapply missing_default; [done|apply absent_at|done|done].
    - unfold with_default. apply chain_error_at. eapply optional_slot_error; first done.
      + exact (malformed [2;2] EchoInstalled).
      + done.
  Qed.

  (* An AttributeError produced inside the descriptor is also
     absence. The resulting namespace is the updated one. *)
  Lemma descriptor_absent d :
    effect_at (with_default model 2 13 d) PickAndRaise (Returned d) EchoInstalled.
  Proof.
    eapply missing_default; [done|exact (trigger_at PickAndRaise)|done|done].
  Qed.

  Definition result valid field (abort : bool) : api_result nat nat :=
    if abort then Raised 7 else answer field (name valid).
End AttrDefault.
