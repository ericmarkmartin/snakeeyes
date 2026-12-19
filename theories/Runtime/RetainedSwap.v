From Stdlib Require Import ssreflect Bool.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Objects CacheProgram ContextEdge LastRoot ExceptionFields ArgumentSwap.

(* The initial ledger already includes both argument loans, even when
   they represent the same object. Each getter adds its own occurrence. *)
Section Ledger.
  Context `{Countable Id}.
  Implicit Types (rs : gmultiset Id) (x y : Id) (h : object_heap Id) (err : option Id).

  Definition save rs x := register rs (Some x).
  Definition earlier order rs x := sample order (save rs x) rs.
  Definition middle order rs x y := sample order (save (save rs x) y) rs.

  Lemma before_read order rs x y :
    sample order (save rs x) (middle order rs x y) = earlier order rs x.
  Proof. by destruct order. Qed.

  Lemma after_read order rs x y :
    sample order (middle order rs x y) (save rs y) = save (earlier order rs x) y.
  Proof. by destruct order. Qed.

  Lemma before_drop order rs x y :
    sample order (middle order rs x y) (save rs x) = save (earlier order rs y) x.
  Proof. destruct order; rewrite /middle /earlier /sample /save /register; multiset_solver. Qed.

  Lemma after_drop order rs x y :
    sample order (save rs y) (middle order rs x y) = earlier order rs y.
  Proof. by destruct order. Qed.

  Definition kept h rs err x := last_root h (register rs err) x = false.

  Lemma saved h rs err x : kept h (save rs x) err x.
  Proof.
    rewrite /kept. have Heq : register (save rs x) err = save (register rs err) x.
    { by destruct err; rewrite /save /register; multiset_solver. }
    rewrite Heq. apply extra_root.
  Qed.

  Lemma pending h rs x : kept h rs (Some x) x.
  Proof. apply extra_root. Qed.

  Lemma installed (s : context_site Id) rs err x : kept (heap s (Some x)) rs err x.
  Proof. exact (edge_keeps_live _ _ _ _ _ (present _ _) (target_edge s x)). Qed.

  Lemma framed order h rs err x y :
    kept h rs err x -> kept h (earlier order rs y) err x.
  Proof.
    destruct order; last done. unfold kept,earlier,sample,save.
    intros Hkeep. apply not_true_is_false. rewrite last_root_exact.
    intros [Hfree Hedges].
    have Hx : x ∉ register rs err.
    { destruct err; rewrite /register in Hfree |- *; multiset_solver. }
    have Hlast : last_root h (register rs err) x = true by apply last_root_exact.
    by rewrite Hlast in Hkeep.
  Qed.
End Ledger.

(* Agreement with the shared public relation requires that the
   field model allow this quiet release at the installation point.
   The count proof separately verifies that it is non-final. *)
Lemma observation {W O E : Type} (m : field_model W O E) order e x w err t :
  commit m Args e (Some x) w t -> release_field m err (args m w e) t t ->
  swap m (λ _ _ a b,b = a) order e x w err x t.
Proof.
  intros Hcommit Hquiet. exists t. split.
  - by exists t.
  - split; first done. have Hsame : Some (args m t e) = Some x := proj1 (proj2 Hcommit).
    destruct order; by inversion Hsame.
Qed.
