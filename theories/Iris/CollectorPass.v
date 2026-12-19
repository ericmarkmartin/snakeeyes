From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import GC.
From SnakeEyes.Iris Require Import Contract Realization Transfer GC.

(* An indexed implementation of PyGC_Collect for cycles preserving
   the enabled setting. The control and indicator resources are framed
   around the indexed update, so recursive and disabled requests do
   not enter that update at all. *)
Section Collector.
  Context {Σ : gFunctors} {W I E : Type}.
  Variable world : I -> W.
  Variable stage : I -> iProp Σ.
  Variable controls : bool -> bool -> iProp Σ.
  Variable indicator : option E -> iProp Σ.

  Definition active w := (∃ i, ⌜w = world i⌝ ∗ stage i)%I.
  Definition runtime (s : gc_state W) err :=
    (controls (enabled s) (collecting s) ∗ active (payload s) ∗ indicator err)%I.

  Lemma expose i : Inj (=) (=) world -> active (world i) ⊣⊢ stage i.
  Proof.
    iIntros (Hinj). iSplit.
    - iDestruct 1 as (j Hij) "H". apply Hinj in Hij. by subst j.
    - iIntros "H". by iExists i; iFrame.
  Qed.

  Variable step : I -> I.
  Variable count : I -> nat.
  Local Notation on s := (enabled s).
  Local Notation busy s := (collecting s).
  Definition subject (s : gc_state I) :=
    (controls (on s) (busy s) ∗ stage (payload s))%I.
  Definition successor (s : gc_state I) :=
    if (on s) && negb (busy s) then step (payload s) else payload s.
  Definition amount (s : gc_state I) :=
    if (on s) && negb (busy s) then Z.of_nat (count (payload s)) else 0%Z.
  Definition entry : binding Σ unit Z :=
    transfer (λ _,subject)
      (λ _ s,subject (GCState (on s) (busy s) (successor s))) (λ _,amount).

  Theorem realize_entry :
    (∀ i,stage i ==∗ stage (step i)) -> realizable entry.
  Proof.
    intros Hupdate. apply transfer_realizable.
    iIntros (_ [[|] [|] i]) "[$ H]"; try done. by iApply Hupdate.
  Qed.

  Variable driver : cycle W.
  Hypothesis correct : ∀ i, collect driver (GCState true false (world i))
    (Z.of_nat (count i)) (GCState true false (world (step i))).

  Theorem implementation : ⊢ collect_spec runtime driver entry.
  Proof.
    iIntros "!>" ([enabled busy w] err) "(Hflags & H & Herr)".
    iDestruct "H" as (i Hw) "Hi". simpl in Hw. subst w.
    set s := GCState enabled busy i.
    iApply (run_transfer _ _ _ tt s with "[Hflags Hi]"); first by iFrame.
    iIntros "[Hflags Hi]".
    iExists (GCState enabled busy (world (successor s))). iSplit.
    - iPureIntro. destruct enabled,busy; [done|apply correct|done|done].
    - iFrame "Hflags Herr". by iExists (successor s); iFrame.
  Qed.
End Collector.
