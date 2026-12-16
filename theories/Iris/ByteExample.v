From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Objects Tracing CheckGraph CacheProgram
  NamespaceProgram ExecProgram PathProgram ByteExecution ByteProgram ExecScene ByteScene ByteTrace.
From SnakeEyes.Iris Require Import Ownership Collection Tracing LoanFrame CountedTransition
  RegisteredStart RegisteredResult GraphTransition RegisteredReply ScalarLoan OperatorPhase
  NamespaceProgram ExecProgram ByteExecution ByteProgram.
Require SnakeEyes.Runtime.CacheScene SnakeEyes.Iris.ExecExample.

Local Notation pool := CacheScene.pool.
Local Ltac live_identity := first [done|apply check_live_exact; by vm_compute].

Lemma support_setup k : NamespaceProgram.supported (setup k) table pool.
Proof.
  destruct ExecExample.support_setup as [Hb Hr Hk Ha Hc Hi].
  constructor; assumption.
Qed.

Lemma object_support k : ExecProgram.supported (object_ops k) table pool.
Proof.
  destruct ExecExample.services as [Hinit Hp Hfile Hr Hf He Ha].
  constructor; first apply support_setup.
  - exact Hp.
  - exact Hfile.
  - intros [] s. change (GraphTransition.available pool (target Some (resolve k s).1)).
    have Hget := Hr tt s. unfold resolve. destruct k,(resolved s); first [exact Hget|live_identity].
  - exact Hf.
  - exact He.
  - exact Ha.
Qed.

Lemma services k : supported (operations k) table pool.
Proof.
  constructor; first apply object_support.
  - intros raw s. change (GraphTransition.available pool (target Some (read_name raw s).1)).
    unfold read_name. case_bool_decide; live_identity.
  - apply decoded.
  - intros raw s. change (GraphTransition.available pool (target Some (read_path raw s).1)).
    unfold read_path. repeat case_bool_decide; live_identity.
  - intros a s. destruct k; live_identity.
Qed.

(* The byte inputs are plain values. Only the interpreter table and
   code start with caller occurrences. All three converted strings
   can coincide with the result without requiring an extra input root. *)
Definition initial_roots : gmultiset nat := {[+ table +]} ⊎ {[+ code +]}.
Lemma initial_live : rooted pool initial_roots.
Proof.
  intros x. rewrite /initial_roots gmultiset_elem_of_disj_union !gmultiset_elem_of_singleton.
  intros [->| ->]; live_identity.
Qed.

Section Cases.
  Context `{!objectsG Σ nat, !ghost_varG Σ (stage * option nat)}.
  Local Notation facts γ := (group_facts γ (records pool)).
  Local Notation store γ η := (CountedTransition.counted γ pool η).
  Local Notation result γ η := (returned γ pool η).
  Definition caller γ k := kept (root γ table) (input scalar (root γ)) (argument k).

  Local Lemma path_value (x : option text) : ⊢ accepted_ref (scalar (Σ:=Σ)) x.
  Proof. by destruct x. Qed.

  Lemma begin_case k :
    ⊢ |==> ∃ γ η, facts γ ∗ caller γ k ∗ store γ η (initial k) initial_roots None.
  Proof.
    iMod (start_counted pool (initial k) initial_roots CacheScene.closed_pool initial_live)
      as (γ η) "(Hfacts & _ & Hroots & Hs)".
    iEval (rewrite /initial_roots big_sepMS_disj_union !big_sepMS_singleton) in "Hroots".
    iDestruct "Hroots" as "[Htable Hco]".
    iModIntro. iExists γ,η. iFrame "Hfacts Hs". iSplitL "Htable"; first done.
    iSplitL "Hco"; last iApply path_value. iSplitL "Hco"; last iApply path_value.
    by iFrame.
  Qed.

  Theorem retained k :
    ⊢ |==> ∃ γ η, facts γ ∗ caller γ k ∗
      result γ η initial_roots (outcome k) (final k).
  Proof.
    iMod (begin_case k) as (γ η) "(Hfacts & Hcaller & Hw)".
    iMod (ByteProgram.execute (operations k) table pool γ η scalar (argument k) (initial k)
      initial_roots (outcome k) (final k) (services k) (recorded k) with "Hcaller Hw")
      as "[Hcaller Hout]".
    iModIntro. iExists γ,η. by iFrame.
  Qed.

  Theorem closed k :
    ⊢ |==> ∃ γ η, facts γ ∗ caller γ k ∗
      store γ η (close (with_release (retire k)) (outcome k) (final k))
        initial_roots (pending (outcome k)).
  Proof.
    iMod (retained k) as (γ η) "(Hfacts & Hcaller & Hout)".
    iMod (release_root (with_release (retire k)) γ pool η initial_roots
      (outcome k) (final k) with "Hout") as "Hw".
    iModIntro. iExists γ,η. by iFrame.
  Qed.
End Cases.
