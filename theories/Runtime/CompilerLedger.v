From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects Ledger CacheLedger StageLedger
  ScopedCall CompilerStages.

(* An arena ticket and syntax tree can have implementation-private
   resources. They do not, by themselves, issue ordinary object roots. *)
Section Ledger.
  Context {S T : Type} `{Countable Id}.
  Local Notation W := (S * gmultiset Id)%type.
  Local Notation give := (issued_roots Some).
  Local Notation scalar := (issued_roots (λ _,None)).
  Variable p : profile S Id Id T.
  Variable q : profile W Id Id T.

  Record links := {
    decode : ∀ raw,tracks ∅ give (filename p raw) (filename q raw);
    drop : consumes (λ x,{[+ x +]}) (retire p) (retire q);
    allocate : tracks ∅ scalar (open_arena p) (open_arena q);
    free : consumes (λ _,∅) (close_arena p) (close_arena q);
    audit : ∀ a,tracks ∅ scalar (notify p a) (notify q a);
    parse : ∀ a,tracks ∅ scalar (read_tree p a) (read_tree q a);
    emit : ∀ a t,tracks ∅ give (write_code p a t) (write_code q a t)
  }.
  Variable Hlinks : links.

  Lemma track_generate a :
    tracks ∅ give (generate p a) (generate q a).
  Proof.
    apply (track_chain _ scalar); [apply (audit Hlinks)| |done]. intros [].
    apply (track_chain _ scalar); [apply (parse Hlinks)|apply (emit Hlinks)|done].
  Qed.

  Lemma track_inside a : tracks ∅ give (inside p a) (inside q a).
  Proof.
    apply (track_chain _ scalar); [apply (allocate Hlinks)| |done].
    intros ticket. exact (track_scoped _ _ _ _ _ _ _ (free Hlinks) (track_generate a)).
  Qed.

  Theorem track_compile a :
    tracks ∅ give (compile p a) (compile q a).
  Proof.
    exact (track_scoped_call Some _ (λ path,inside p (a.1,path)) _ _
      (λ path,inside q (a.1,path)) _ (drop Hlinks) (decode Hlinks a.2)
      (λ path,track_inside (a.1,path))).
  Qed.
End Ledger.
