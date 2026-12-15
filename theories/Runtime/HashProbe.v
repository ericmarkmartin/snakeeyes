From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import base decidable tactics.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Number Calls Mutation ProbeOrder.

Inductive index_entry := EmptyBucket | DeletedBucket | Occupied (index : nat).

(* Split dictionaries can share a resident key yet lack the value
   in this particular dictionary. Sets store their key as the value. *)
Record hash_entry (O : Type) := HashEntry {
  resident_key : O;
  saved_hash : Z;
  stored_value : option O
}.
Arguments HashEntry {O} _ _ _.
Arguments resident_key {O} _.
Arguments saved_hash {O} _.
Arguments stored_value {O} _.

Definition entry_pair {O} (r : hash_entry O) :=
  option_map (λ value, (resident_key r,value)) (stored_value r).

(* The table token identifies the backing keys allocation, not its
   contents. The saved entry index is separate from the probe bucket. *)
Record hash_table (O : Type) := HashTable {
  token : nat;
  capacity : Z;
  bucket_index : Z -> index_entry;
  row : nat -> option (hash_entry O)
}.
Arguments HashTable {O} _ _ _ _.
Arguments token {O} _.
Arguments capacity {O} _.
Arguments bucket_index {O} _.
Arguments row {O} _.

Definition active_pair {O} (t : hash_table O) kv :=
  exists i r, row t i = Some r /\ entry_pair r = Some kv.

Record probe_protocol (W O P E : Type) (maximum : Z) := {
  order : probe_order P;
  contents : table_kind -> W -> O -> hash_table O;
  compute_hash : O -> effect W (hash_value maximum) E;
  comparison : comparison_model W O E;
  (* For exact Unicode shortcuts where no callback can occur. *)
  local_equal : table_kind -> W -> O -> O -> option bool;
  release_key : O -> option E -> W -> W -> Prop
}.
Arguments order {W O P E maximum} _.
Arguments contents {W O P E maximum} _.
Arguments compute_hash {W O P E maximum} _.
Arguments comparison {W O P E maximum} _.
Arguments local_equal {W O P E maximum} _.
Arguments release_key {W O P E maximum} _.

Definition probe_result (O P : Type) := (P + option (O * O))%type.
Inductive probe_plan (O P : Type) :=
| Immediate (result : probe_result O P)
| CompareResident (allocation index : nat) (resident : O).
Arguments Immediate {O P} _.
Arguments CompareResident {O P} _ _ _.

Section Probe.
  Context {W O P E : Type} {maximum : Z} `{EqDecision O}.
  Variable m : probe_protocol W O P E maximum.
  Variable kind : table_kind.
  Variable x key : O.
  Local Notation table w := (contents m kind w x).
  Local Notation hash := (hash_value maximum).
  Local Notation result := (probe_result O P).
  Local Notation compare resident := (compare_bool (comparison m) Equal resident key).
  Local Notation next w pos := (advance (order m) kind (capacity (table w)) pos).

  Definition first (h : hash) w := initial (order m) kind (capacity (table w)) (hash_Z h).
  Definition collision resident := cleanup (release_key m) resident (compare resident).

  (* A general dictionary checks identity before comparing saved
     hashes. A set checks the hash first. Only an actual collision
     requires capturing a resident key across a callback. *)
  Definition inspect_entry w (h : hash) pos i r : probe_plan O P :=
    let resident := resident_key r in
    let found := Immediate (inr (entry_pair r)) in
    let skip := Immediate (inl (next w pos)) in
    let equal_hash := Z.eqb (saved_hash r) (hash_Z h) in
    if bool_decide (resident = key) then
      match kind with Dictionary => found | SetTable => if equal_hash then found else skip end
    else if equal_hash then
      match local_equal m kind w resident key with
      | Some true => found
      | Some false => match kind with
        | Dictionary => skip
        | SetTable => CompareResident (token (table w)) i resident
        end
      | None => CompareResident (token (table w)) i resident
      end
    else skip.

  Definition plan h pos w : probe_plan O P :=
    match bucket_index (table w) (at_bucket (order m) pos) with
    | EmptyBucket => Immediate (inr None)
    | DeletedBucket => Immediate (inl (next w pos))
    | Occupied i => match row (table w) i with
      | Some r => inspect_entry w h pos i r
      | None => Immediate (inl (next w pos))
      end
    end.

  (* Compare the allocation token before reading the original entry.
     If it is still the same key, fetch the value in the latest world.
     A replacement value alone does not trigger another comparison. *)
  Definition current_entry w allocation i resident :=
    if Nat.eqb (token (table w)) allocation then
      match row (table w) i with
      | Some r => if bool_decide (resident_key r = resident) then Some r else None
      | None => None
      end
    else None.

  Definition resume h pos allocation i resident (matched : bool) w : result :=
    match current_entry w allocation i resident with
    | None => inl (first h w)
    | Some r => if matched then inr (entry_pair r) else inl (next w pos)
    end.

  Definition probe_step h pos : effect W result E := λ w,
    match plan h pos w with
    | Immediate decision => succeed decision w
    | CompareResident stamp i resident =>
        chain (collision resident)
          (λ matched mid, succeed (resume h pos stamp i resident matched mid) mid) w
    end.

  Inductive probe (h : hash) : P -> effect W (option (O * O)) E :=
  | ProbeAgain pos w pos' mid out after :
      probe_step h pos w (Returned (inl pos')) mid ->
      probe h pos' mid out after -> probe h pos w out after
  | ProbeDone pos w found after :
      probe_step h pos w (Returned (inr found)) after -> probe h pos w (Returned found) after
  | ProbeError pos w e after :
      probe_step h pos w (Raised e) after -> probe h pos w (Raised e) after.

  Definition known_hash h : effect W (option (O * O)) E := λ w, probe h (first h w) w.
  Definition table_lookup := chain (compute_hash m key) known_hash.

  Lemma inspect_active w h pos i r kv :
    inspect_entry w h pos i r = Immediate (inr (Some kv)) -> entry_pair r = Some kv.
  Proof.
    rewrite /inspect_entry. case_bool_decide.
    - destruct kind; [|destruct (Z.eqb (saved_hash r) (hash_Z h))]; congruence.
    - destruct (Z.eqb (saved_hash r) (hash_Z h)); last discriminate.
      destruct (local_equal m kind w (resident_key r) key) as [[|]|]; destruct kind; congruence.
  Qed.

  Lemma immediate_active h pos w kv :
    plan h pos w = Immediate (inr (Some kv)) -> active_pair (table w) kv.
  Proof.
    rewrite /plan. destruct (bucket_index (table w) (at_bucket (order m) pos))
      as [| |i] eqn:Hbucket; try discriminate.
    destruct (row (table w) i) as [r|] eqn:Hrow; last discriminate.
    intros Hfound. exists i,r. split; first done. exact (inspect_active _ _ _ _ _ _ Hfound).
  Qed.

  Lemma captured_key h pos w stamp index resident :
    plan h pos w = CompareResident stamp index resident ->
    stamp = token (table w) /\ exists r, row (table w) index = Some r /\
      resident_key r = resident /\ resident ≠ key /\ saved_hash r = hash_Z h.
  Proof.
    rewrite /plan. destruct (bucket_index (table w) (at_bucket (order m) pos))
      as [| |i]; try discriminate.
    destruct (row (table w) i) as [r|] eqn:Hrow; last discriminate.
    rewrite /inspect_entry. case_bool_decide as Hkey.
    - destruct kind; [|destruct (Z.eqb (saved_hash r) (hash_Z h))]; discriminate.
    - destruct (Z.eqb (saved_hash r) (hash_Z h)) eqn:Hhash; last discriminate.
      apply Z.eqb_eq in Hhash.
      destruct (local_equal m kind w (resident_key r) key) as [[|]|];
        try destruct kind; try discriminate; intros [= <- <- <-]; (split; [done|by exists r]).
  Qed.

  Lemma current_exact w stamp index resident r :
    current_entry w stamp index resident = Some r <->
      token (table w) = stamp /\ row (table w) index = Some r /\ resident_key r = resident.
  Proof.
    rewrite /current_entry. destruct (Nat.eqb (token (table w)) stamp) eqn:Hsame.
    - apply Nat.eqb_eq in Hsame. destruct (row (table w) index); last by split; [discriminate|intros [_ [He _]]; discriminate].
      case_bool_decide; split; intros; naive_solver.
    - apply Nat.eqb_neq in Hsame. by split; [discriminate|intros [He _]; contradiction].
  Qed.

  Lemma resume_active h pos stamp i resident b w kv :
    resume h pos stamp i resident b w = inr (Some kv) -> active_pair (table w) kv.
  Proof.
    rewrite /resume. destruct (current_entry w stamp i resident) as [r|] eqn:Hentry; last discriminate.
    apply current_exact in Hentry as [_ [Hrow _]]. destruct b; last discriminate.
    intros [= Hpair]. by exists i, r.
  Qed.

  Lemma step_active h pos w kv after :
    probe_step h pos w (Returned (inr (Some kv))) after -> active_pair (table after) kv.
  Proof.
    rewrite /probe_step. destruct (plan h pos w) as [decision|stamp i resident] eqn:Hplan.
    - intros [He ->]. injection He as <-. exact (immediate_active _ _ _ _ Hplan).
    - rewrite chain_returned. intros (b & mid & _ & He & ->).
      injection He as He. symmetry in He. exact (resume_active _ _ _ _ _ _ _ _ He).
  Qed.

  Lemma probe_active h pos w out after :
    probe h pos w out after ->
    match out with Returned (Some kv) => active_pair (table after) kv | _ => True end.
  Proof.
    intros Hprobe. induction Hprobe; first done; last done.
    destruct found as [kv|]; last done. eapply step_active; eassumption.
  Qed.

  Lemma lookup_active w kv after :
    table_lookup w (Returned (Some kv)) after -> active_pair (table after) kv.
  Proof.
    rewrite /table_lookup chain_returned. intros (h & mid & _ & Hlookup).
    exact (probe_active _ _ _ _ _ Hlookup).
  Qed.

  Lemma immediate_at h pos w decision :
    plan h pos w = Immediate decision -> effect_at (probe_step h pos) w (Returned decision) w.
  Proof. intros Hplan out after. by rewrite /probe_step Hplan. Qed.

  Lemma compared_at h pos w stamp i resident b mid after :
    plan h pos w = CompareResident stamp i resident ->
    effect_at (compare resident) w (Returned b) mid ->
    (forall final, release_key m resident None mid final <-> final = after) ->
    effect_at (probe_step h pos) w (Returned (resume h pos stamp i resident b after)) after.
  Proof.
    intros Hplan Hcmp Hdrop out final. rewrite /probe_step Hplan.
    apply (chain_success_at _ _ b w after).
    - apply (cleanup_at _ _ _ _ _ mid); done.
    - by intros.
  Qed.

  Lemma comparison_failed h pos w stamp i resident e mid after :
    plan h pos w = CompareResident stamp i resident ->
    effect_at (compare resident) w (Raised e) mid ->
    (forall final, release_key m resident (Some e) mid final <-> final = after) ->
    effect_at (probe_step h pos) w (Raised e) after.
  Proof.
    intros Hplan Hcmp Hdrop out final. rewrite /probe_step Hplan.
    apply (chain_error_at _ _ e w after).
    apply (cleanup_at _ _ _ _ _ mid); done.
  Qed.

  Definition finish_probe h (step : api_result result E) : effect W (option (O * O)) E :=
    match step with
    | Returned (inl pos') => probe h pos'
    | Returned (inr found) => succeed found
    | Raised e => λ w out after, out = Raised e /\ after = w
    end.

  Lemma probe_at h pos w decision mid :
    effect_at (probe_step h pos) w decision mid ->
    forall out after, probe h pos w out after <-> finish_probe h decision mid out after.
  Proof.
    intros Hstep out after. split.
    - intros Hprobe. inversion Hprobe; subst;
        match goal with H : probe_step _ _ _ _ _ |- _ => apply Hstep in H as [<- ->] end; done.
    - destruct decision as [[pos'|found]|e].
      + intros Htail. eapply ProbeAgain; [by apply Hstep|exact Htail].
      + intros [-> ->]. apply ProbeDone. by apply Hstep.
      + intros [-> ->]. apply ProbeError. by apply Hstep.
  Qed.

  Lemma stale_entry h pos w stamp i resident b :
    (token (table w) ≠ stamp \/ forall r, row (table w) i = Some r -> resident_key r ≠ resident) ->
    resume h pos stamp i resident b w = inl (first h w).
  Proof.
    intros Hchange. rewrite /resume. destruct (current_entry w stamp i resident) as [r|] eqn:Hrow; last done.
    apply current_exact in Hrow as [Hsame [Hrow Hkey]].
    destruct Hchange as [Hbad|Hbad]; [contradiction|by destruct (Hbad r Hrow Hkey)].
  Qed.

  Lemma replacement_value h pos w stamp i resident r :
    token (table w) = stamp -> row (table w) i = Some r -> resident_key r = resident ->
    resume h pos stamp i resident true w = inr (entry_pair r).
  Proof.
    intros Hsame Hrow Hkey. rewrite /resume.
    by rewrite (proj2 (current_exact w stamp i resident r) (conj Hsame (conj Hrow Hkey))).
  Qed.

  Variable valid : W -> O -> Prop.
  Definition collision_safe :=
    forall h pos w stamp i resident b mid, valid w x ->
      plan h pos w = CompareResident stamp i resident ->
      collision resident w (Returned b) mid -> valid mid x.

  Lemma step_safe h pos w decision mid :
    collision_safe -> valid w x -> probe_step h pos w (Returned decision) mid -> valid mid x.
  Proof.
    intros Hsafe Hvalid. rewrite /probe_step. destruct (plan h pos w) eqn:Hplan.
    - by intros [_ ->].
    - rewrite chain_returned. intros (b & after & Hcmp & _ & ->). eapply Hsafe; eassumption.
  Qed.

  Lemma probe_safe h pos w out after :
    collision_safe -> probe h pos w out after -> valid w x ->
    match out with Returned _ => valid after x | Raised _ => True end.
  Proof.
    intros Hsafe Hprobe. induction Hprobe; intros Hvalid.
    - apply IHHprobe. eapply step_safe; eassumption.
    - eapply step_safe; eassumption.
    - done.
  Qed.

  (* A concrete binding receives only reachable positions and tickets.
     It never has to probe an arbitrary index in a backing allocation. *)
  Inductive reachable (h : hash) : P -> W -> Prop :=
  | InitialProbe w : valid w x -> reachable h (first h w) w
  | ContinuedProbe pos w pos' mid :
      reachable h pos w -> probe_step h pos w (Returned (inl pos')) mid -> reachable h pos' mid.

  Lemma reachable_valid h pos w :
    collision_safe -> reachable h pos w -> valid w x.
  Proof.
    intros Hsafe Hreachable. induction Hreachable; first done.
    eapply step_safe; eassumption.
  Qed.

  Definition reviewed h pos stamp i resident b w :=
    exists original, reachable h pos original /\
      plan h pos original = CompareResident stamp i resident /\
      collision resident original (Returned b) w.

  (* Partial correctness imposes no retry cap. If a callback changes
     the table on every visit, this inductive relation cannot manufacture
     a terminal result from the infinite sequence of invalidations. *)
  Lemma no_completion h (again : P -> W -> Prop) :
    (forall pos w out after, again pos w -> probe_step h pos w out after ->
      exists next, out = Returned (inl next) /\ again next after) ->
    forall pos w out after, again pos w -> ~probe h pos w out after.
  Proof.
    intros Hretry pos w out after Hstart Hrun. revert Hstart.
    induction Hrun as [pos w pos' mid out after Hstep Htail IH|pos w hit after Hstep|pos w e after Hstep];
      intros Hstart; destruct (Hretry _ _ _ _ Hstart Hstep) as (next & He & Hagain);
      try discriminate.
    injection He as ->. by apply IH.
  Qed.
End Probe.
