From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects Mutation Number DictWalk DictStorage
  ProbeOrder HashProbe.

Section Combined.
  Context {O : Type}.
  Variable stamp : nat.
  Variable size : Z.
  Variable index : Z -> index_entry.
  Variable hashing : nat -> Z.
  Variable xs : cells O.

  (* A combined dictionary stores key/value pairs in the same cells
     used by traversal. Hashes are cached at insertion and supplied
     separately from the logical payload. *)
  Definition combined_row i :=
    match xs !! i with
    | Some (Some (k,v)) => Some (HashEntry k (hashing i) (Some v))
    | _ => None
    end.

  Definition combined := HashTable stamp size index combined_row.

  Lemma cell_entry i r :
    row combined i = Some r <->
      exists k v, xs !! i = Some (Some (k,v)) /\ r = HashEntry k (hashing i) (Some v).
  Proof.
    cbn [combined row].
    rewrite /combined_row.
    destruct (xs !! i) as [[[k v]|]|] eqn:Hrow; split; try discriminate.
    - intros [= <-]. by exists k,v.
    - intros (a & b & [= <- <-] & ->). done.
    - intros (a & b & He & _). discriminate.
    - intros (a & b & He & _). discriminate.
  Qed.

  Lemma active_index kv :
    active_pair combined kv <-> exists i, xs !! i = Some (Some kv).
  Proof.
    split.
    - intros (i & r & Hrow & Hitem). apply cell_entry in Hrow as (k & v & Hrow & ->).
      injection Hitem as <-. by exists i.
    - intros (i & Hrow). destruct kv as [k v].
      exists i,(HashEntry k (hashing i) (Some v)). split; last done.
      apply cell_entry. by exists k,v.
  Qed.

  Lemma active_entries kv :
    active_pair combined kv <-> kv ∈ live_entries xs.
  Proof.
    rewrite active_index -list_elem_of_lookup.
    induction xs as [|[pair|] rest IH]; simpl; first by rewrite !elem_of_nil.
    - rewrite !elem_of_cons. naive_solver.
    - rewrite elem_of_cons. naive_solver.
  Qed.
End Combined.

Section Indexing.
  Context {W O E : Type} {maximum : Z} `{EqDecision O}.
  Variable m : probe_protocol W O perturb_cursor E maximum.
  Variable kind : table_kind.
  Variable x key : O.
  Local Notation table w := (contents m kind w x).
  Local Notation size w := (capacity (table w)).
  Local Notation next w pos := (advance (order m) kind (size w) pos).

  Lemma skip_index w h pos i r pos' :
    inspect_entry m kind x key w h pos i r = Immediate (inl pos') -> pos' = next w pos.
  Proof.
    rewrite /inspect_entry. case_bool_decide.
    - destruct kind; [|destruct (Z.eqb (saved_hash r) (hash_Z h))]; congruence.
    - destruct (Z.eqb (saved_hash r) (hash_Z h)); last congruence.
      destruct (local_equal m kind w (resident_key r) key) as [[|]|]; destruct kind; congruence.
  Qed.

  Lemma skip_plan h pos w pos' :
    plan m kind x key h pos w = Immediate (inl pos') -> pos' = next w pos.
  Proof.
    rewrite /plan. destruct (bucket_index (table w) (at_bucket (order m) pos))
      as [| |i]; [discriminate|congruence|].
    destruct (row (table w) i) as [r|]; last congruence.
    apply skip_index.
  Qed.

  Variable valid : W -> O -> Prop.
  Hypothesis Horder : order m = cpython_order maximum.
  Hypothesis Hsize : forall w, valid w x -> (0 < size w)%Z.
  Hypothesis Hstable : forall w after,
    valid w x -> valid after x -> token (table w) = token (table after) -> size w = size after.

  Lemma reachable_cursor h pos w :
    collision_safe m kind x key valid ->
    reachable m kind x key valid h pos w -> cursor_valid (size w) pos.
  Proof.
    intros Hsafe Hreachable. induction Hreachable as
      [w Hvalid|pos w pos' mid Hreach IH Hstep].
    - rewrite /first Horder. apply first_valid. by apply Hsize.
    - have Hvalid := reachable_valid _ _ _ _ _ _ _ _ Hsafe Hreach.
      have Hmid := step_safe _ _ _ _ _ _ _ _ _ _ Hsafe Hvalid Hstep.
      rewrite /probe_step in Hstep.
      destruct (plan m kind x key h pos w) as [choice|stamp i resident] eqn:Hplan.
      + destruct Hstep as [He ->]. injection He as <-. apply skip_plan in Hplan.
        rewrite Hplan Horder. apply next_valid; first by apply Hsize. done.
      + apply chain_returned in Hstep as (b & after & _ & He & ->).
        apply captured_key in Hplan as [-> _].
        rewrite /resume in He.
        destruct (current_entry m kind x after (token (table w)) i resident) as [r|] eqn:Hentry.
        * destruct b; first discriminate. injection He as ->.
          apply current_exact in Hentry as [Htoken _].
          rewrite Horder. apply next_valid; first by apply Hsize.
          by rewrite (Hstable after w Hmid Hvalid Htoken).
        * injection He as ->. rewrite /first Horder. apply first_valid. by apply Hsize.
  Qed.

  Lemma reachable_address h pos w :
    collision_safe m kind x key valid ->
    reachable m kind x key valid h pos w -> (0 <= at_bucket (order m) pos < size w)%Z.
  Proof.
    intros Hsafe Hreachable. rewrite Horder. apply valid_address.
    exact (reachable_cursor h pos w Hsafe Hreachable).
  Qed.
End Indexing.
