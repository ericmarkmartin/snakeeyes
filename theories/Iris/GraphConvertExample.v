From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Indexed Collections Sequence SequenceStorage
  HintExample ArrayDrainExample GraphCollection GraphCollectionAPI GraphCopy GraphConvert
  ConvertIterator GraphFast GraphCollectionExample.
From SnakeEyes.Iris Require Import Ownership GraphCollection GraphCollectionExample
  GraphList GraphCopy GraphConvert ConvertIterator GraphFast GraphFastTwice GraphSliceExample.

Local Notation state := (queue_state nat).
Local Notation here := GraphCollectionExample.cfg.

Definition as_list := GraphCollection.committed here incoming ListPayload 8 [9].
Definition both := publish here as_list TuplePayload sample 9 [].
Definition twin := publish here original ListPayload sample 9 [].
Definition drained := publish here mid TuplePayload [] 9 [].

Definition reject (_ : nat) := TypeFault.
Definition classify (e : nat) := Nat.eqb e 6.
Definition describe (msg : list Z) (_ : nat) :=
  match msg with [] => TypeFault | _ => Overflow end.
Definition errors := CollectionConfig GraphCollectionExample.ops 4 7
  (λ event, match event with Overflow => 7 | _ => 6 end).
Definition interrupted := GraphCollection.cancelled incoming EndError one ListPayload.

Lemma after_mixed :
  contents (storage here) ListPayload both 8 = Some sample /\
  contents (storage here) TuplePayload both 9 = Some sample /\
  waiting both = [] /\ waiting twin = sample.
Proof. by repeat split. Qed.

Lemma empty_cache : cached here cache drained.
Proof. exists (fresh_header GraphCollectionExample.ops TuplePayload). by split. Qed.

Section Cases.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat),
            !ghost_varG Σ (option nat), !ghost_varG Σ (queue_state nat)}.
  Variable base : collection_model state nat nat.
  Variable seq : sequence_ops state nat nat.
  Local Notation source := ({[+ 4 +]} : gmultiset nat).
  Local Notation pair := (source ⊎ {[+ 8 +]}).
  Local Notation triple := (pair ⊎ {[+ 9 +]}).
  Local Notation store := (managed here).
  Local Notation run γ η δ ζ k :=
    (ConvertIterator.execute here γ η δ ζ None Available one reject k base).

  Lemma setup :
    ⊢ |==> ∃ γ η δ ζ, store γ η δ ζ incoming source None ∗ root γ 4.
  Proof.
    iMod (initialize sample [8;9] (pair_ready sample) live_sample) as (γ η δ ζ) "[Hw Hx]".
    iDestruct (GraphList.empty here γ η δ ζ incoming source None eq_refl with "Hw") as "Hw".
    iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.

  (* Drain the iterator once, copy that result to a tuple, and retain
     the tuple. The last list copy now lacks space. *)
  Lemma mixed :
    ⊢ |==> ∃ γ η δ ζ, store γ η δ ζ both (triple ⊎ {[+ 9 +]}) (Some 7) ∗
      root γ 4 ∗ root γ 8 ∗ root γ 9 ∗ root γ 9.
  Proof.
    iMod setup as (γ η δ ζ) "[Hw Hx]".
    iMod (run γ η δ ζ ListPayload incoming source 4 I with "Hx Hw") as "(Hx & Hw & Hy & _)".
    iMod (run γ η δ ζ TuplePayload as_list pair 8 I with "Hy Hw") as "(Hy & Hw & Hz & _)".
    iMod (run γ η δ ζ TuplePayload both triple 9 I with "Hz Hw") as "(Hz & Hw & Hv & _)".
    iMod (run γ η δ ζ ListPayload both (triple ⊎ {[+ 9 +]}) 8 I with "Hy Hw")
      as "(Hy & Hw & _)".
    iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.

  (* The exact tuple is read directly. Its pending iterator queue
     still owns all three occurrences when both copies are live. *)
  Lemma untouched :
    ⊢ |==> ∃ γ η δ ζ, store γ η δ ζ twin triple None ∗
      root γ 4 ∗ root γ 8 ∗ root γ 9.
  Proof.
    iMod setup as (γ η δ ζ) "[Hw Hx]".
    iMod (fresh_copy here γ η δ ζ incoming source TuplePayload sample 8 [9]
      eq_refl live_sample with "Hw") as "[Hw Hy]".
    iMod (run γ η δ ζ ListPayload original pair 8 I with "Hy Hw") as "(Hy & Hw & Hz & _)".
    iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.

  Lemma exhausted :
    ⊢ |==> ∃ γ η δ ζ, store γ η δ ζ drained (triple ⊎ {[+ 9 +]}) None ∗
      root γ 4 ∗ root γ 8 ∗ root γ 9 ∗ root γ 9.
  Proof.
    iMod setup as (γ η δ ζ) "[Hw Hx]".
    iMod (run γ η δ ζ TuplePayload incoming source 4 I with "Hx Hw") as "(Hx & Hw & Hy & _)".
    iMod (fresh_copy here γ η δ ζ mid pair TuplePayload [] 9 [] eq_refl with "Hw")
      as "[Hw Hz]"; first by intros y Hy; set_solver.
    iMod (ConvertIterator.execute here γ η δ ζ cache Available zero reject TuplePayload
      base drained triple 4 empty_cache with "Hx Hw") as "(Hx & Hw & Hv & _)".
    iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.

  Local Notation active γ η δ ζ := (GraphCopy.runtime errors γ η δ ζ None).
  Local Notation twice γ η δ ζ f :=
    (execute_twice errors γ η δ ζ None f one reject classify describe base seq).

  Lemma errors_setup :
    ⊢ |==> ∃ γ η δ ζ, active γ η δ ζ incoming None ∗ root γ 4 ∗ root γ 5.
  Proof.
    iMod setup as (γ η δ ζ) "[Hw Hx]".
    have Hlive : live (heap incoming) 5 by eexists; reflexivity.
    iMod (issue here γ η δ ζ incoming source None 5 Hlive with "Hw") as "[Hw Hy]".
    iDestruct "Hw" as "[[%Hsafe Hw] Hr]".
    have Hready : safe errors incoming.
    { destruct Hsafe as [Hs Ho Hclasses Hmemory Hreport Hdistinct Havailable].
      constructor; try done.
      intros []; try exact Hmemory; exact (Hreport Other). }
    iModIntro. iExists γ,η,δ,ζ. iSplitR "Hx Hy"; last by iFrame.
    iSplit; first done. iExists (source ⊎ {[+ 5 +]}). by iFrame.
  Qed.

  Lemma fast_stream :
    ⊢ |==> ∃ γ η δ ζ, active γ η δ ζ as_list None ∗ root γ 4 ∗ root γ 5 ∗ root γ 8.
  Proof.
    iMod errors_setup as (γ η δ ζ) "(Hw & Hx & Hy)".
    iMod (twice γ η δ ζ Available 4 [65%Z] incoming with "Hx Hw") as "(Hx & Hz & Hw)".
    iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.

  (* Both acquisitions report six. The nonempty diagnostic installs
     seven, then the empty diagnostic reuses the original identity. *)
  Lemma diagnostic :
    ⊢ |==> ∃ γ η δ ζ, active γ η δ ζ incoming (Some 6) ∗ root γ 4 ∗ root γ 5.
  Proof.
    iMod errors_setup as (γ η δ ζ) "(Hw & Hx & Hy)".
    iMod (twice γ η δ ζ Available 5 [65%Z] incoming with "Hy Hw") as "(Hy & _ & Hw)".
    iDestruct "Hw" as "[_ Hw]". iDestruct "Hw" as (rs) "Hw".
    iMod (GraphList.clear errors γ η δ ζ incoming rs 7 with "Hw") as "Hw".
    iMod (twice γ η δ ζ Available 5 [] incoming with "Hy [Hw]") as "(Hy & _ & Hw)".
    { iSplit; first done. by iExists rs. }
    iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.

  (* The very same six raised after iteration is preserved. The
     diagnostic is used only for acquisition errors. *)
  Lemma late_fault :
    ⊢ |==> ∃ γ η δ ζ, active γ η δ ζ interrupted (Some 6) ∗ root γ 4 ∗ root γ 5.
  Proof.
    iMod errors_setup as (γ η δ ζ) "(Hw & Hx & Hy)".
    iMod (twice γ η δ ζ EndError 4 [65%Z] incoming with "Hx Hw") as "(Hx & _ & Hw)".
    iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.
End Cases.
