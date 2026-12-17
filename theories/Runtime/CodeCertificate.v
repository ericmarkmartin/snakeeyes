From Stdlib Require Import ssreflect Setoid.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects ScopedCall CompilerStages.

Section Certificate.
  Context {W O E T : Type}.
  Variable p : profile W O E T.
  Variable cert : W -> O -> O -> W -> Prop.

  (* The certificate relates the decoded name in the first world to
     fields of the resulting code after both cleanup steps. *)
  Lemma generated raw path u co t :
    with_file p raw path u (Returned co) t ↔
    ∃ opened audited tree parsed emitted closed,
      open_arena p u (Returned tt) opened ∧
      notify p (raw,path) opened (Returned tt) audited ∧
      read_tree p (raw,path) audited (Returned tree) parsed ∧
      write_code p (raw,path) tree parsed (Returned co) emitted ∧
      close_arena p tt None emitted closed ∧ retire p path None closed t.
  Proof.
    split.
    - intros (closed & Hbody & Hdrop).
      unfold inside,scoped in Hbody. rewrite chain_returned in Hbody.
      destruct Hbody as ([] & opened & Hopen & emitted & Hrun & Hclose).
      unfold generate in Hrun. rewrite chain_returned in Hrun.
      destruct Hrun as ([] & audited & Haudit & Hparse).
      rewrite chain_returned in Hparse. destruct Hparse as (tree & parsed & Hr & He).
      exists opened,audited,tree,parsed,emitted,closed. done.
    - intros (opened & audited & tree & parsed & emitted & closed &
        Hopen & Haudit & Hr & He & Hclose & Hdrop).
      exists closed. split; last done. unfold inside,scoped. rewrite chain_returned.
      exists tt,opened. split; first done. exists emitted. split; last done.
      unfold generate. rewrite chain_returned. exists tt,audited. split; first done.
      rewrite chain_returned. by exists tree,parsed.
  Qed.

  (* Only reachable emissions require a certificate. In particular,
     an audit hook may have changed the world before the parser ran. *)
  Definition emission :=
    ∀ a s path u opened audited tree parsed co t,
      filename p a.2 s (Returned path) u ->
      open_arena p u (Returned tt) opened ->
      notify p (a.1,path) opened (Returned tt) audited ->
      read_tree p (a.1,path) audited (Returned tree) parsed ->
      write_code p (a.1,path) tree parsed (Returned co) t -> cert u path co t.

  Theorem fields_after_release :
    emission ->
    (∀ u path co t v,cert u path co t -> close_arena p tt None t v -> cert u path co v) ->
    (∀ u path co v w,cert u path co v -> retire p path None v w -> cert u path co w) ->
    fields p cert.
  Proof.
    intros Hemit Hclose Hretire a s path u co w Hfile Hrun.
    apply generated in Hrun as (op & au & tree & pr & t & v & Ho & Ha & Hr & He & Hc & Hd).
    have Ht := Hemit a s path u op au tree pr co t Hfile Ho Ha Hr He.
    exact (Hretire _ _ _ v _ (Hclose _ _ _ t _ Ht Hc) Hd).
  Qed.

  Lemma no_output :
    (∀ a tree s co t,write_code p a tree s (Returned co) t -> False) -> fields p cert.
  Proof.
    intros Hfail a s path u co t _ Hrun.
    apply generated in Hrun as (op & au & tree & pr & v & w & _ & _ & _ & He & _).
    exact (False_rect _ (Hfail _ _ _ _ _ He)).
  Qed.
End Certificate.
