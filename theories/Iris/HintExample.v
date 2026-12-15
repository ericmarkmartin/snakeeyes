From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects CheckGraph Length
  LengthHint HintProgram HintExample.
From SnakeEyes.Iris Require Import Contract Ownership GraphBootstrap GraphTransition
  PoolCall Realization LengthHint HintProgram.

Definition reserved : list obj :=
  [Meta; Source; Method; Value; TypeFault; Other; Negative; Overflow; Iterator; Target; Item].
Definition descriptor x := ObjectRecord Meta
  (match x with Meta => ClassBases [] | _ => Objects.Ordinary end) ∅ [].
Definition pool : object_heap obj :=
  list_to_map ((λ x, (x,Some (descriptor x))) <$> reserved).

Lemma pool_closed : heap_closed pool.
Proof. apply check_closed_exact. vm_compute. reflexivity. Qed.

Lemma pool_live x : live pool x.
Proof. apply check_live_exact. destruct x; vm_compute; reflexivity. Qed.

Section Pool.
  Context `{!objectsG Σ obj, !ghost_varG Σ (world * option obj)}.

  Lemma initialize w :
    ⊢ |==> ∃ γ η, state (W := world) γ pool η w None ∗ root γ Source.
  Proof.
    iMod (start_pool pool w {[+ Source +]} pool_closed
      (λ x _, pool_live x)) as (names cell) "[Hw Hsrc]".
    rewrite big_sepMS_singleton. iModIntro. iExists names,cell. by iFrame.
  Qed.

  Variable γ : object_names.
  Variable η : gname.
  Local Notation runtime := (state (W:=world) γ pool η).
  Local Notation hold := (root γ Source).

  Lemma run_hint r default w :
    let answer := HintProgram.run (scenario r) default Source w in
    hold -∗ runtime w None ==∗ hold ∗ runtime answer.2 (pending answer.1).
  Proof. exact (execute γ pool η (scenario r) default pool_live Source w). Qed.

  Lemma run_reentered w :
    hold -∗ runtime w None ==∗ hold ∗ runtime
      (Release Value None :: Release Method None :: Invoke :: Lookup ::
       Clear TypeFault :: Measure :: w) None.
  Proof. exact (run_hint Reentered eight w). Qed.

  Lemma run_caught w :
    hold -∗ runtime w None ==∗ hold ∗ runtime
      (Clear TypeFault :: Release Method (Some TypeFault) :: Invoke :: Lookup :: w) None.
  Proof. exact (run_hint (CallFails TypeFault) eight w). Qed.

  Lemma run_alias w :
    hold -∗ runtime w None ==∗ hold ∗ runtime
      (Release Source (Some TypeFault) :: Report TypeFault :: Release Source None ::
       Invoke :: Lookup :: w) (Some TypeFault).
  Proof. exact (run_hint Alias ten w). Qed.

  Lemma run_extreme w :
    hold -∗ runtime w None ==∗ hold ∗ runtime
      (Release Value (Some Overflow) :: Report Overflow :: Release Method None ::
       Invoke :: Lookup :: w) (Some Overflow).
  Proof. exact (run_hint (Answer (Integer (-129))) ten w). Qed.
End Pool.
