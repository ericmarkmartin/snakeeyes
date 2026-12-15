From Stdlib Require Import List ssreflect.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Collections Mutation
  ProbeOverride TemporaryKey SetMembership.
Import ListNotations.

(* Replay the existing hash and rich comparison traces once the
   constructor has delivered the one-resident mutable table. *)
Definition release_table x err w after := after = emit w (DropAnswer x err).
Definition released s := emit (final s) (DropAnswer 2 (pending (member_result s))).

Section Probe.
  Variable model : collection_model world nat failure.
  Lemma check_temporary src w s :
    effect_at (set_call model false src) w (Returned 2) (start s) ->
    callable model tables false src 4 w /\
    effect_at (SetMembership.membership model tables release_table false src 4)
      w (member_result s) (released s).
  Proof.
    intros Hmake.
    exact (TemporaryKey.checked_at (SetMembership.allowed tables) (set_call model false)
      (key_call tables (ContainsKey SetTable)) release_table src 4 w 2 (start s)
      (member_result s) (final s) (released s) Hmake eq_refl
      (ProbeOverride.membership SetTable s) ltac:(by intros)).
  Qed.
End Probe.

Lemma hash_error_drops :
  history (released HashFailure) =
    [Call 5 [4]; DropTarget 5 (Some KeyFailure); DropAnswer 2 (Some KeyFailure)].
Proof. reflexivity. Qed.

Lemma comparison_error_drops :
  history (released EqualityFailure) =
    [Call 5 [4]; DropTarget 5 None; DropAnswer 7 None;
     Call 6 [3;4]; DropTarget 6 (Some KeyFailure); DropResident 3 (Some KeyFailure);
     DropAnswer 2 (Some KeyFailure)].
Proof. reflexivity. Qed.

Lemma retry_after_resize :
  history (released Resize) =
    [Call 5 [4]; DropTarget 5 None; DropAnswer 7 None;
     Call 6 [3;4]; DropTarget 6 None; DropAnswer 8 None; DropResident 3 None;
     Call 6 [3;4]; DropTarget 6 None; DropAnswer 8 None; DropResident 3 None;
     DropAnswer 2 None].
Proof. reflexivity. Qed.

Lemma finalizer_installs_key :
  history (released Reinsert) =
    [Call 5 [4]; DropTarget 5 None; DropAnswer 7 None;
     Call 6 [3;4]; DropTarget 6 None; DropAnswer 8 None; DropResident 3 None;
     Call 5 [4]; DropTarget 5 None; DropAnswer 7 None; Reinstalled;
     DropAnswer 2 None].
Proof. reflexivity. Qed.
