From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects CacheProgram.

(* For an object result, a caller may take the raised exception on
   error and keep the resulting reference on either exit. The original
   result still records which branch ran. *)
Definition reply_id {O} (out : api_result O O) :=
  match out with Returned x => x | Raised e => e end.

Section Roots.
  Context `{Countable Id}.
  Variable rs : gmultiset Id.
  Variable out : api_result Id Id.

  Definition reply_roots := rs ⊎ {[+ reply_id out +]}.

  Lemma captured : register (register rs (issued Some out)) (pending out) = reply_roots.
  Proof. by unfold reply_roots; destruct out. Qed.

  Lemma restored : reply_roots ∖ {[+ reply_id out +]} = rs.
  Proof. unfold reply_roots. multiset_solver. Qed.
End Roots.
