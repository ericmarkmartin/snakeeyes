From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Objects Attributes Result Effects EffectTrace BuiltinHasattr.
From SnakeEyes.Palladium Require Import Expression ExpressionEffects ExpressionFrame ExpressionExact
  FrameExact GetterHeap PresenceGraph PresenceLookup PresenceProgram.

Import Watched FieldTest WatchCall.

(* A completed expression reports the first operand. The second
   operand observes the receiver after the first call, including any
   finalization triggered by discarding its intermediate result. *)
Theorem watch_observed which pinned supplied :
  effect_at (frame_execution body (api pinned) (args which supplied))
    initial (Returned (answer which)) (finish which pinned).
Proof.
  pose p := phase_after which pinned.
  pose mid := Snapshot p [].
  apply exact_frame; first by exists code.
  eapply exact_call with (f := 22) (mid := initial) (ready := finish which pinned)
    (xs := [answer which;field p]).
  - by apply exact_local.
  - eapply exact_cons with (mid := mid).
    + eapply exact_call with (f := function which) (mid := initial) (ready := initial)
        (xs := [2;6]) (out := Returned (answer which)).
      * by apply exact_local.
      * eapply exact_cons; first by apply exact_local. eapply exact_cons; last apply exact_no_args.
        by eapply exact_literal with (key := read_key).
      * exact (test_at which pinned).
    + eapply exact_cons; last apply exact_no_args.
      eapply exact_call with (f := 8) (mid := mid) (ready := mid)
        (xs := [field p]) (out := Returned (field p)).
      * by apply exact_local.
      * eapply exact_cons; last apply exact_no_args.
        eapply exact_get with (x := 2) (mid := mid) (name := 6) (next := mid)
          (out := Returned (field p)).
        -- by apply exact_local.
        -- by eapply exact_literal with (key := read_key).
        -- exact (second_at which pinned).
      * done.
  - done.
Qed.

Corollary watch_result which pinned :
  effect_at (frame_execution body (api pinned) (args which pinned))
    initial (Returned (answer which)) (finish which pinned).
Proof. apply watch_observed. Qed.

Corollary watch_checked which pinned :
  effect_at (frame_execution body (fast pinned) (args which pinned))
    initial (Returned (answer which)) (finish which pinned).
Proof. intros r t. rewrite guarded. apply watch_result. Qed.

(* The same test result can be followed by different observations.
   Keeping the third formal even though it is never read matters. *)
Example observed_lifetimes :
  frame_execution body (fast false) (args CheckPresence false)
    initial (Returned 26) (Snapshot Released [11]) ∧
  frame_execution body (fast true) (args CheckPresence true)
    initial (Returned 26) (Snapshot Detached [13]) ∧
  frame_execution body (fast false) (args ReadAttribute false)
    initial (Returned 14) (Snapshot Detached [13]).
Proof.
  split; first by apply watch_checked. split; by apply watch_checked.
Qed.

Example missing_or_invalid pinned :
  effect_at (invoke pinned 3 [2;12]) initial (Returned 27) initial ∧
  effect_at (invoke pinned 3 [2;2]) initial (Raised 7) initial.
Proof.
  split.
  - exact (BuiltinPresence.read_at constants _ _ _ _ _ _ (checked_missing pinned initial)).
  - exact (BuiltinPresence.read_at constants _ _ _ _ _ _ (checked_invalid pinned initial)).
Qed.
