From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects Ledger CacheLedger
  ProductDrop ExtendLoan PathDecode PathLedger ByteExecution.

Section Accounting.
  Context {S : Type} `{Countable Id}.
  Local Notation W := (S * gmultiset Id)%type.
  Local Notation give := (issued_roots Some).
  Local Notation single := (λ x : Id,{[+ x +]} : gmultiset Id).
  Variable p : profile S Id Id.
  Variable q : profile W Id Id.

  Record links := {
    names : ∀ raw,tracks ∅ give (decode_name p raw) (decode_name q raw);
    path_link : PathLedger.links (paths p) (paths q);
    objects : ∀ a,tracks ∅ give (evaluate p a) (evaluate q a)
  }.
  Variable Hlink : links.

  Definition paths_owned := opt_roots single.
  Definition saved_owned := both_roots single paths_owned.
  Definition all_owned := both_roots saved_owned paths_owned.

  Lemma path_occurrence x :
    issued_roots id (Returned x) = paths_owned x.
  Proof.
    destruct x as [v|]; last done.
    change ((∅ ⊎ {[+ v +]} : gmultiset Id) = {[+ v +]}). by rewrite left_id.
  Qed.

  Lemma track_partial a :
    tracks ∅ (issue saved_owned) (partial p a) (partial q a).
  Proof.
    apply (track_extend _ single id).
    - apply (drop _ _ (path_link Hlink)).
    - apply track_single,(names Hlink).
    - intros n. apply track_decode,(path_link Hlink).
    - intros n c. by rewrite path_occurrence.
  Qed.

  Lemma partial_consumed :
    consumes saved_owned (release_partial p) (release_partial q).
  Proof.
    apply consume_both; [|apply consume_optional]; apply (drop _ _ (path_link Hlink)).
  Qed.

  (* Source precedes cached in the cleanup order, whichever one was
     acquired first. Reordering a multiset retains alias multiplicity. *)
  Lemma track_inputs a :
    tracks ∅ (issue all_owned) (inputs p a) (inputs q a).
  Proof.
    apply (track_extend _ saved_owned id).
    - apply partial_consumed.
    - apply track_partial.
    - intros b. apply track_source,(path_link Hlink).
    - intros [n c] src. rewrite path_occurrence /all_owned /saved_owned
        /both_roots /pack /=. multiset_solver.
  Qed.

  Theorem track_execute a :
    tracks ∅ give (execute p a) (execute q a).
  Proof.
    apply (track_scope all_owned).
    - apply consume_both; first apply partial_consumed.
      apply consume_optional,(drop _ _ (path_link Hlink)).
    - apply track_inputs.
    - intros d. apply (objects Hlink).
  Qed.
End Accounting.
