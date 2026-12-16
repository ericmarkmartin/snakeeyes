From Stdlib Require Import ssreflect.
From stdpp Require Import list gmultiset.
From SnakeEyes.Runtime Require Import Result Objects CacheScene CacheProgram
  ImportSurface ImportRunner ImportScene ByteImportRunner ByteImportScene
  ByteImportSchedule ByteLifetime.
Require SnakeEyes.Runtime.CacheSchedule.

(* Two byte imports of the same spelling can decode to different
   identities. Only equality for this one cache key is needed. *)
Definition other := original.
Definition normalize x := if Nat.eqb x other then name else x.
Definition alias s := match slot s with Brief => other | _ => name end.
Definition decode_again bytes s :=
  match decode LastOwner bytes s with
  | (Returned _,t) => (Returned (alias t),t)
  | failed => failed
  end.

Fixpoint releases (events : list event) : nat :=
  match events with
  | [] => 0
  | Release x None :: rest => if Nat.eqb x transient then S (releases rest) else releases rest
  | _ :: rest => releases rest
  end.

(* Only the second release invokes the finalizer. It stores itself as
   the value of its loader's key. Once rescued, subsequent decrefs and
   eviction cannot schedule this finalizer again. *)
Definition rescue x err s :=
  let t := retire x err s in
  if Nat.eqb x transient && Nat.eqb (releases (history (cache s))) 1
  then State (plan t) (install (cache t) Brief) (imports t)
  else t.

Definition ops : CacheProgram.program state nat := {|
  mapping := mapping operations; exact := exact operations;
  null_object := none_value; spec_name := spec_key; flag_name := flag_key;
  query := λ b args,query operations b (args.1,normalize args.2);
  attribute := attribute operations; evaluate := evaluate operations;
  invoke := invoke operations; dispose := rescue; prune := prune operations
|}.
Definition rescue_hooks : ImportSurface.callbacks state nat := {|
  cache_ops := ops; notify := auditor; fetch := temporary;
  spelling := λ s x,spelling services s (normalize x)
|}.
Definition source : ByteImportRunner.source state nat := {|
  callbacks := rescue_hooks; decode_name := decode_again; strict := λ _,true
|}.

Lemma normalized s : normalize (alias s) = name.
Proof. rewrite /alias. by destruct (slot s). Qed.

Lemma valid : lawful source.
Proof.
  intros bytes s key t. change (decode_name source) with decode_again.
  rewrite /decode_again. destruct (decode LastOwner bytes s) as [[x|e] u] eqn:H; last discriminate.
  intros [= <- <-].
  have Hdecoded : decode_name (fixture LastOwner) bytes s = (Returned x,u) by exact H.
  have Hname : x = name.
  { unfold decode in H. case_bool_decide; first by injection H.
    by destruct (bool_decide (bytes = invalid) && repaired LastOwner); injection H. }
  subst x. change (spelling _ u (alias u)) with (spelling services u (normalize (alias u))).
  rewrite normalized. exact (correct LastOwner bytes s name u Hdecoded).
Qed.

Definition begin := initial LastOwner.
Definition before := ByteImportSchedule.delivered LastOwner.
Definition resurrected := append before Brief (Release transient None).
Definition repeated :=
  from_empty Brief
    (history (cache resurrected) ++ CacheSchedule.read ++ [Spec transient] ++
     CacheSchedule.read ++ [Release transient None;Release other None;
       Release transient None;Release other None]) ByteImportSchedule.hooks.

Lemma first_allowed : allowed source encoded begin.
Proof. exists encoded. split; first done. split; [discriminate|done]. Qed.
Lemma second_allowed : allowed source encoded resurrected.
Proof. exists encoded. split; first done. split; [discriminate|done]. Qed.
Lemma first : run_bytes source encoded begin = (Returned transient,before).
Proof. by vm_compute. Qed.
Lemma first_drop : rescue transient None before = resurrected.
Proof. by vm_compute. Qed.
Lemma second : run_bytes source encoded resurrected = (Returned transient,repeated).
Proof. by vm_compute. Qed.

Lemma no_repeat x err s :
  2 ≤ releases (history (cache s)) -> rescue x err s = retire x err s.
Proof.
  intros H. unfold rescue.
  have Hneq : Nat.eqb (releases (history (cache s))) 1 = false by apply Nat.eqb_neq; lia.
  by rewrite Hneq Bool.andb_false_r.
Qed.
Lemma no_reload :
  imports repeated = imports resurrected ∧ slot repeated = Brief ∧
  releases (history (cache repeated)) = 4.
Proof. by vm_compute. Qed.
