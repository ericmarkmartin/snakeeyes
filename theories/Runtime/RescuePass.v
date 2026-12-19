From Stdlib Require Import ssreflect List.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Tracing Finalizers Result ContextCases
  ArgsFinalizer ArgumentDisposal ArgumentRescue CyclicArguments CollectorPass.
Require SnakeEyes.Runtime.GC.
Import ListNotations.

(* There is just one registered finalizer. The successful class method
   has the effect specified in CyclicArguments.ops. The public cycle
   relation still permits any completed pass, including an empty one
   when all armed objects are reachable. *)
Lemma must_run : ¬ready waiting.
Proof.
  intros Hready. destruct selection as [Harmed [_ [Hcand _]]].
  have Hdead := proj2 (proj1 (candidate_lookup _ _ _ _) Hcand).
  exact (Hdead (Hready payload Harmed)).
Qed.

Lemma only_effect x t : finalize_one ops x waiting t -> t = escaped.
Proof.
  intros (_ & reply & (out & mid & [-> [_ [_ [-> ->]]]] & ->) & _ & _ & ->).
  by vm_compute.
Qed.

Lemma no_armed h : silent (FinalizerWorld h rs (flags true)).
Proof. intros x. rewrite /armed /= /flags lookup_singleton_Some. by intros [_ ?]. Qed.

Lemma rescue : settled ops waiting escaped.
Proof.
  apply (forced ops waiting escaped escaped must_run).
  - exists payload. have Hp := first_pass.
    inversion Hp as [|? ? ? u ? Hcall Htail]; subst.
    by rewrite -(only_effect _ _ Hcall).
  - exact only_effect.
  - apply unchanged,no_armed.
Qed.

(* A client can release a context edge between two calls. Repeated
   calls also have defined behavior in both the kept and dead states. *)
Inductive phase := Awaiting | Revived | Detached | Retired.
Definition world i :=
  match i with
  | Awaiting => waiting
  | Revived => escaped
  | Detached => cleared
  | Retired => FinalizerWorld removed rs (flags true)
  end.
Definition checked i := match i with Awaiting => escaped | _ => world i end.
Definition next i := match i with Awaiting | Revived => Revived | _ => Retired end.
Definition count i := match i with Detached => 1 | _ => 0 end.

Lemma unique i : settled ops (world i) (checked i).
Proof. destruct i; first exact rescue. all: apply unchanged,no_armed. Qed.
Lemma sweep_post i : retire (checked i) = world (next i).
Proof.
  destruct i; try exact escaped_stable.
  - destruct second_sweep as (_ & _ & _ & Hgraph).
    change (FinalizerWorld (graph (retire cleared)) rs (flags true) = world Retired).
    by rewrite Hgraph.
  - by vm_compute.
Qed.
Lemma count_post i : size (reclaimed (checked i)) = count i.
Proof.
  destruct i.
  - exact (proj1 (proj2 first_sweep)).
  - exact (proj1 (proj2 first_sweep)).
  - exact (proj1 (proj2 (proj2 second_sweep))).
  - by vm_compute.
Qed.
Lemma active i n after :
  GC.collect (traced_cycle ops) (GC.GCState true false (world i)) n after ↔
  n = Z.of_nat (count i) ∧ after = GC.GCState true false (world (next i)).
Proof. by rewrite (exact_count ops _ _ _ _ (unique i)) count_post sweep_post. Qed.

Definition identify (w : finalizer_world nat) :=
  match finalizers w !! payload with
  | Some false => Awaiting
  | _ =>
    match graph w !! payload, graph w !! src with
    | Some (Some _), Some (Some d) =>
        if bool_decide (payload ∈ extra_edges d) then Revived else Detached
    | _, _ => Retired
    end
  end.
Lemma identifies i : identify (world i) = i.
Proof. by destruct i; vm_compute. Qed.
Lemma injective : Inj (=) (=) world.
Proof. intros i j Heq. by rewrite -(identifies i) Heq identifies. Qed.
