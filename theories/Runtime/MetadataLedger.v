From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects CacheProgram Ledger CacheLedger
  ScopedCall DiscardThen ModuleMetadata.

Section Accounting.
  Context {S : Type} `{Countable Id}.
  Local Notation W := (world S Id).
  Local Notation give := (issued_roots Some).
  Variable p : profile S Id Id.
  Variable q : profile W Id Id.

  Record links := {
    acquire : ∀ n,tracks ∅ give (prepare p n) (prepare q n);
    path : ∀ s rs co,filename q (s,rs) co = filename p s co;
    resolve : tracks ∅ give (external p) (external q);
    fix_call : ∀ a,tracks ∅ give (fixup p a) (fixup q a);
    eval : ∀ a,tracks ∅ give (evaluate p a) (evaluate q a);
    drop : consumes (λ x,{[+ x +]}) (release p) (release q)
  }.
  Variable Hlink : links.

  Lemma track_invoke args : tracks ∅ give (invoke p args) (invoke q args).
  Proof.
    apply track_scoped_call; [apply (drop Hlink)|apply (resolve Hlink)|intros;apply (fix_call Hlink)].
  Qed.

  Lemma track_configure a : tracks ∅ give (configure p a) (configure q a).
  Proof.
    intros s rs out t more. unfold configure.
    have -> : select q (s,rs ⊎ ∅) a = select p s a by rewrite /select (path Hlink).
    apply track_invoke.
  Qed.

  Theorem track_execute a : tracks ∅ give (execute p a) (execute q a).
  Proof.
    apply track_scoped_call; [apply (drop Hlink)|apply (acquire Hlink)|].
    intros d. apply track_after; [apply track_configure|apply (drop Hlink)|apply (eval Hlink)].
  Qed.
End Accounting.
