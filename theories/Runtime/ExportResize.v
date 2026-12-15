From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import list gmap.
From SnakeEyes.Runtime Require Import Result Effects Indexed StringMutation BufferExports
  BufferAccess ByteArrayExports.
Local Open Scope Z_scope.

Section Pinned.
  Context {W O B K T E : Type}.
  Variable changes : mutation_model W O E.
  Variable access : access_model W O B K T E.

  (* The alias evidence is needed only on successful acquisition. An
     arbitrary exporter is free to put a different owner in the view. *)
  Definition direct x target data w :=
    forall i acquired, acquire access x 0 w (Returned i) acquired ->
      provider i = target /\ storage_view changes MutableBytes acquired target data.

  Definition guarded target data n : effect W unit E :=
    λ w out after, resize changes MutableBytes target data n w target data out after /\
      if n =? Z.of_nat (length data)
      then out = Returned tt /\ after = w
      else retained changes ActiveExport w out after.

  Definition probe x target data n : effect W unit E :=
    chain (acquire access x 0) (λ i, cleanup (BufferAccess.release access) i
      (guarded target data n)).

  Lemma probe_success x target data n w after :
    probe x target data n w (Returned tt) after ->
    n = Z.of_nat (length data) /\
    exists i acquired, acquire access x 0 w (Returned i) acquired /\
      BufferAccess.release access i None acquired after.
  Proof.
    rewrite /probe chain_returned. intros (i & mid & Hg & ready & [_ Hr] & Hdrop).
    destruct (n =? _) eqn:Heq; last by destruct Hr as (e & He & _).
    apply Z.eqb_eq in Heq. destruct Hr as [_ ->]. split; first done. by exists i,mid.
  Qed.

  Lemma probe_failure x target data n w e after :
    probe x target data n w (Raised e) after ->
    acquire access x 0 w (Raised e) after \/
    exists i mid failed, acquire access x 0 w (Returned i) mid /\
      n ≠ Z.of_nat (length data) /\ fail changes ActiveExport mid e failed /\
      storage_view changes MutableBytes failed target data /\
      BufferAccess.release access i (Some e) failed after.
  Proof.
    rewrite /probe chain_raised.
    intros [H|(i & mid & Hg & failed & [[_ [_ Hv]] Hr] & Hd)]; first by left.
    destruct (n =? _) eqn:Heq; first by destruct Hr.
    apply Z.eqb_neq in Heq. destruct Hr as (err & [= ->] & Hfail).
    right. by exists i,mid,failed.
  Qed.

  Lemma probe_empty x target w after out :
    probe x target [] 0 w out after ->
    (exists e, out = Raised e /\ acquire access x 0 w (Raised e) after) \/
    (out = Returned tt /\ exists i mid, acquire access x 0 w (Returned i) mid /\
      BufferAccess.release access i None mid after).
  Proof.
    intros H. destruct out as [[]|e].
    - right. split; first done. exact (proj2 (probe_success _ _ _ _ _ _ H)).
    - destruct (probe_failure _ _ _ _ _ _ _ H) as [Hbad|(? & ? & ? & _ & Hne & _)].
      + left. by exists e.
      + by exfalso; apply Hne.
  Qed.

  Lemma probe_nonempty x target w data out after :
    data ≠ [] -> probe x target data 0 w out after ->
    exists e, out = Raised e /\
      (acquire access x 0 w (Raised e) after \/
       exists i mid failed, acquire access x 0 w (Returned i) mid /\
         fail changes ActiveExport mid e failed /\
         storage_view changes MutableBytes failed target data /\
         BufferAccess.release access i (Some e) failed after).
  Proof.
    intros Hne H. destruct out as [[]|e].
    - destruct (probe_success _ _ _ _ _ _ H) as [Hlen _]. by destruct data.
    - exists e. split; first done.
      destruct (probe_failure _ _ _ _ _ _ _ H) as [Hbad|(i & mid & failed & Hg & _ & Hrest)].
      + by left.
      + right. by exists i,mid,failed.
  Qed.
End Pinned.

Section Checked.
  Context {B W E T O : Type} `{Countable T, Countable O}.
  Variable changes : mutation_model W O E.
  Variable project : W -> byte_state T O B.
  Hypothesis reflects : reflects_arrays changes project.

  Lemma guarded_from_ticket w t view old n y data out after :
    valid_byte_state (project w) -> active_exports (project w) !! t = Some view ->
    storage_view changes MutableBytes w (exporter view) old -> 0 <= n ->
    resize changes MutableBytes (exporter view) old n w y data out after ->
    y = exporter view /\ data = old /\
      guarded changes (exporter view) old n w out after.
  Proof.
    intros Hv Ht Hs Hn Hr.
    destruct (resize_during_export changes project reflects w t view old n y data out after
      Hv Ht Hs Hn Hr) as [-> [-> Hcheck]].
    split; first done. split; first done. split; first done.
    by rewrite (export_extent changes project reflects _ _ _ _ Hv Ht Hs) in Hcheck.
  Qed.
End Checked.
