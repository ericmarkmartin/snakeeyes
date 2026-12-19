From caesium Require Import notation.
From SnakeEyes.Runtime Require Import NativeExamples.
From SnakeEyes.CAPI Require Import NativeMachine NativeSpace NativeStart NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedCallbacks MixedPrograms.
From SnakeEyes.CPython Require Import NoArgsSteps VectorServices DispatchLink DispatchRelayWP
  ThreadSupply ReplyService MaskService ProbeBinding VectorProbeInstance.

(* Only the class and the callable are read by C. Other object
   references are distinct opaque handles in this configuration. *)
Definition probe_address (x : nat) : loc :=
  if decide (x = 11%nat) then probe_object else
  if decide (x = 1%nat) then probe_class else
  slot (40 + x) (2048 + 16 * x).

Definition probe_pointers : pointers nat.
Proof.
  refine (Pointers probe_address _ _).
  - intros x y Heq. have H := f_equal snd Heq.
    unfold probe_address in H. repeat case_match; cbn [probe_object probe_class slot snd] in H; lia.
  - intros x. unfold probe_address. repeat case_match; discriminate.
Defined.

Definition probe_pick s (_ : observed) (_ : nat) := probe_target s.

Lemma probe_installed s w :
  relay_ready symbols_here probe_sites (probe_start s)
    (call_link probe_pointers probe_sites (probe_pick s) (probe_start s) w 11%nat).
Proof.
  split; first done. split; first done. split; first by left.
  split; first done. split.
  - exact (image_ready probe_sites (probe_start s) probe_object (probe_target s) 448 368 464
      probe_class (probe_flags s) 48 (i2v (probe_flags s) u64) (probe_offset s)
      (probe_code s) (probe_image s)).
  - split; first by right. split; first by left. split; first done.
    intros u x a Ha. destruct s; inversion Ha. split; [done|discriminate].
Qed.

(* The checker and exception read are services at this table.
   Neither needs to dereference the reader's result. *)
Lemma probe_test s r σ :
  σ.(st_fntbl) = (probe_start s).(st_fntbl) ->
  test_ready probe_pointers probe_sites r σ ∧ capacity σ (checker_space probe_sites σ).
Proof.
  intros H. split.
  - split; left; by rewrite H.
  - unfold checker_space. rewrite H. change (capacity σ 0). exists 8192.
    split; first by exists 1024. split; first by vm_compute.
    split; first by vm_compute. intros p Hp. lia.
Qed.
