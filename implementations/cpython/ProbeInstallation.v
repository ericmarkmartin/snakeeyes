From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.CAPI Require Import NativeMachine NativeStart NativeReserve NativeFraming NativeReclaim.
From SnakeEyes.Examples.CFunctions Require Import MixedCallbacks MixedPrograms.
From SnakeEyes.CPython Require Import VectorServices VectorProbe VectorProbeInstance VectorProbePath
  DispatchLink DispatchRelayWP PendingFields ReplyService ProbeRelay ProbeReplay.

(* One installation can be safe for a particular result without
   providing addressable storage for every abstract Python object. *)
Record reader_installation (s : probe_case) (r : api_result nat nat) (σ : state) := {
  reader_image : extends_heap (probe_heap s) σ.(st_heap);
  reader_lookup : probe_link 192 448 368 464 σ;
  reader_dispatch : ∀ w, relay_ready symbols_here probe_sites σ
    (call_link probe_pointers probe_sites (probe_pick s) σ w 11%nat);
  reader_checker : test_ready probe_pointers probe_sites r σ
}.

(* The count mask and the reply checker are never on the stack at
   the same time. Use a single reservation for either one. *)
Definition reader_pairs σ := S (Nat.pred (checker_space probe_sites σ)).
Definition reader_space s σ :=
  reserve (probe_base_at s σ) (probe_end s).(st_heap) σ (6 + reader_pairs σ).

Lemma test_grows {Id} (ptr : pointers Id) c r σ h :
  extends_heap σ.(st_heap) h ->
  test_ready ptr c r σ -> test_ready ptr c r (entry_state σ h).
Proof.
  intros Hmore [H Hpending]. split.
  - destruct H as [H|H]; first by left.
    right. by eapply growing_bounds.
  - by apply (pending_grows _ _ _ _ _ _ Hmore).
Qed.

Lemma probe_installation s r : reader_installation s r (probe_start s).
Proof.
  constructor.
  - split; first done. split; first done. apply probe_valid.
  - apply probe_code.
  - apply probe_installed.
  - exact (proj1 (probe_test s r (probe_start s) eq_refl)).
Qed.

Lemma probe_available s : reader_space s (probe_start s).
Proof. exact (probe_space s). Qed.
