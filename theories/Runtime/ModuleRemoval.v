From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects Lookup Mutation Names Modules ImportCache
  ImportExecution PreserveError StatusFilter.

(* Resolve the interpreter's current module table after the operation
   has failed. A mapping's KeyError counts as absence. A KeyError from
   a dictionary key's own hash or comparison remains a real failure. *)
Record profile (W O E : Type) := {
  direct : W -> bool;
  pop : O -> effect W unit E;
  erase : O -> effect W unit E;
  missing : E -> bool;
  clear : E -> W -> W -> Prop;
  combine : E -> E -> W -> E -> W -> Prop
}.
Arguments direct {W O E} _.
Arguments pop {W O E} _.
Arguments erase {W O E} _.
Arguments missing {W O E} _.
Arguments clear {W O E} _.
Arguments combine {W O E} _.

Section Removal.
  Context {W O E : Type}.
  Variable p : profile W O E.

  Definition delete name : effect W unit E := λ s,
    if direct p s then pop p name s else silence (missing p) (clear p) (erase p name) s.

  Definition remove name := recovering (delete name) (combine p).

  Lemma completed name old s t :
    delete name s (Returned tt) t -> remove name old s old t.
  Proof. intros H. apply recover_iff. by left. Qed.

  Lemma recovery_cases name old s e t :
    remove name old s e t ↔
      (delete name s (Returned tt) t ∧ e = old) ∨
      (∃ other u,delete name s (Raised other) u ∧ combine p old other u e t).
  Proof. apply recover_iff. Qed.

  Lemma escaped name s e t :
    delete name s (Raised e) t ↔
      if direct p s then pop p name s (Raised e) t
      else erase p name s (Raised e) t ∧ missing p e = false.
  Proof. unfold delete. destruct (direct p s); [done|apply forwarded]. Qed.

  Lemma mapping_miss name old s e u t :
    direct p s = false -> erase p name s (Raised e) u -> missing p e = true ->
    clear p e u t -> remove name old s old t.
  Proof.
    intros Hmap Hdel Htest Hclear. apply completed. unfold delete. rewrite Hmap.
    apply silenced. right. by exists e,u.
  Qed.
End Removal.

Section Projection.
  Context {W A O P E : Type}.
  Variable m : execution_model W A O P E.
  Local Notation reg := (registry m).
  Local Notation ns := (names (module_ops reg)).

  Definition project : profile W O E := {|
    direct := λ w,exact_dict reg w (table reg w);
    pop := λ name w,ImportExecution.pop m (table reg w) name w;
    erase := λ name w,write_call (writes ns) ItemWrite (table reg w) name None w;
    missing := is_missing (lookups ns) Item;
    clear := clear_missing (lookups ns);
    combine := chain_error m
  |}.

  Theorem delete_exact name s out t :
    delete project name s out t ↔ ImportExecution.delete m name s out t.
  Proof.
    unfold delete,ImportExecution.delete. cbn [project direct].
    destruct (exact_dict reg s (table reg s)); [done|by rewrite silence_iff].
  Qed.

  Theorem remove_exact name old s e t :
    remove project name old s e t ↔ ImportExecution.remove m name old s e t.
  Proof.
    unfold remove,recovering,preserve. split.
    - intros (u & r & v & -> & Hdel & Hmerge).
      exists r,v. split; first by apply delete_exact. by destruct r.
    - intros (r & v & Hdel & Hmerge).
      exists s,r,v. split; first done. split; first by apply delete_exact. by destruct r.
  Qed.
End Projection.
