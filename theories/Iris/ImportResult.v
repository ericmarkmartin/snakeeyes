From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace OnError Text Codecs Modules
  ImportCache RelativeNames ImportLevel DirectImport.
From SnakeEyes.Iris Require Import Contract ImportLevel Precondition.

Section Agreement.
  Context {W O P E : Type}.
  Variable m : importer W O P E.
  Local Notation ops := (module_ops (registry (resolution m))).
  Local Notation strings := (Codecs.strings (codec_ops ops)).

  Definition plain_name key w :=
    ∃ s, payload strings w key = Some s ∧ s ≠ [] ∧ first_part s = None.

  (* The existing client postcondition states success in terms of
     obtain and the two releases. It retains the full object relation
     on failure. Both clauses exactly characterize this specialization. *)
  Theorem result_step key w r t :
    plain_name key w ->
    direct_result m key w r t ↔ direct_step m key w r t.
  Proof.
    intros (s & Htext & Hne & Hdot).
    destruct r as [x|e]; last exact (direct_exact m key s None None w _ _ Htext Hne Hdot).
    split.
    - intros (mid & Hget & Hrelease). exists t. split; last done.
      apply chain_returned. exists key,w. split; first done.
      apply chain_returned. exists x,mid. split; first done. by exists mid.
    - rewrite -(direct_exact m key s None None w _ _ Htext Hne Hdot).
      exact (direct m key s None None w x t Htext Hne Hdot).
  Qed.

  Lemma result_api key w r t :
    plain_name key w ->
    direct_result m key w r t ↔ import_object m (Some key) None None None 0 w r t.
  Proof.
    intros Hplain. rewrite (result_step _ _ _ _ Hplain).
    destruct Hplain as (s & Htext & Hne & Hdot).
    symmetry. exact (direct_exact m key s None None w _ _ Htext Hne Hdot).
  Qed.

  Context {Σ : gFunctors} {Handle : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receive : Handle -> O -> iProp Σ.

  (* The state-dependent precondition excludes relative names,
     malformed names, and names requiring a recursive import. *)
  Definition direct_spec := unary_when runtime receive plain_name (direct_result m).

  Lemma restrict_direct entry :
    unary_spec runtime receive (direct_step m) entry -∗ direct_spec entry.
  Proof.
    apply restrict_unary. intros key w r t Hplain.
    by apply (result_step key w r t Hplain).
  Qed.
End Agreement.
