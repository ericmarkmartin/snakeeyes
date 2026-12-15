From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import base decidable tactics.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectLoop Number Calls Mutation
  ProbeOrder HashProbe.

(* Insertion needs a destination as well as an answer. A terminal
   [None] means that the search accepted an existing key. *)
Inductive set_slot := Unused (index : Z) | Reuse (index : Z).
Definition slot_number slot := match slot with Unused i | Reuse i => i end.
Definition set_cursor (P : Type) := (P * option Z)%type.
Definition decision (P : Type) := (set_cursor P + option set_slot)%type.
Inductive insertion_plan (O P : Type) :=
| Direct (next : decision P)
| Compare (allocation index : nat) (resident : O).
Arguments Direct {O P} _.
Arguments Compare {O P} _ _ _.

Definition available {O} (table : hash_table O) slot :=
  match slot with
  | Unused i => bucket_index table i = EmptyBucket
  | Reuse i => bucket_index table i = DeletedBucket
  end.

Section Search.
  Context {W O P E : Type} {maximum : Z} `{EqDecision O}.
  Variable m : probe_protocol W O P E maximum.
  Variable x key : O.
  Variable h : hash_value maximum.
  Local Notation table w := (contents m SetTable w x).
  Local Notation next w p := (advance (order m) SetTable (capacity (table w)) p).
  Local Notation bucket p := (at_bucket (order m) p).
  Local Notation position := (set_cursor P).
  Local Notation inspect p w := (plan m SetTable x key h p w).
  Local Notation test r := (collision m key r).
  Local Notation compare r := (compare_bool (comparison m) Equal r key).

  Definition start w : position := (first m SetTable x h w,None).

  (* A later equality callback may have filled the remembered slot.
     Validate it at the point of use, restarting from the original hash. *)
  Definition vacancy (c : position) w : decision P :=
    match c.2 with
    | None => inr (Some (Unused (bucket c.1)))
    | Some i =>
        match bucket_index (table w) i with
        | DeletedBucket => inr (Some (Reuse i))
        | _ => inl (start w)
        end
    end.

  Definition inspect_slot (c : position) w : insertion_plan O P :=
    match bucket_index (table w) (bucket c.1) with
    | EmptyBucket => Direct (vacancy c w)
    | DeletedBucket => Direct (inl (next w c.1,Some (bucket c.1)))
    | Occupied _ =>
        match inspect c.1 w with
        | Immediate (inl p) => Direct (inl (p,c.2))
        | Immediate (inr _) => Direct (inr None)
        | CompareResident stamp i resident => Compare stamp i resident
        end
    end.

  (* set_add_entry accepts positive equality before consulting the
     allocation and resident again. A negative answer must be checked. *)
  Definition review (c : position) stamp i resident (b : bool) w : decision P :=
    if b then inr None else
      match current_entry m SetTable x w stamp i resident with
      | Some _ => inl (next w c.1,c.2)
      | None => inl (start w)
      end.

  Definition insertion_step c : effect W (decision P) E := λ w,
    match inspect_slot c w with
    | Direct d => succeed d w
    | Compare stamp i resident =>
        chain (test resident) (λ b mid, succeed (review c stamp i resident b mid) mid) w
    end.
  Definition search := run_from insertion_step start.

  Lemma confirmed c stamp i resident w :
    review c stamp i resident true w = inr None.
  Proof. done. Qed.

  Lemma changed c stamp i resident w :
    (token (table w) ≠ stamp \/ forall r, row (table w) i = Some r -> resident_key r ≠ resident) ->
    review c stamp i resident false w = inl (start w).
  Proof.
    intros Hchanged. rewrite /review.
    destruct (current_entry m SetTable x w stamp i resident) as [r|] eqn:Hr; last done.
    apply current_exact in Hr as [Hsame [Hr Hkey]].
    destruct Hchanged as [Hbad|Hbad]; [contradiction|by destruct (Hbad _ Hr Hkey)].
  Qed.

  Lemma vacancy_free c w slot :
    bucket_index (table w) (bucket c.1) = EmptyBucket ->
    vacancy c w = inr (Some slot) -> available (table w) slot.
  Proof.
    intros Hempty. rewrite /vacancy. destruct c.2 as [i|]; last by intros [= <-].
    destruct (bucket_index (table w) i) eqn:Hi; try discriminate. by intros [= <-].
  Qed.

  Lemma selected_free c w slot :
    inspect_slot c w = Direct (inr (Some slot)) -> available (table w) slot.
  Proof.
    rewrite /inspect_slot. destruct (bucket_index (table w) (bucket c.1)) eqn:Hslot.
    - intros [= Hfree]. by apply vacancy_free with c.
    - discriminate.
    - by destruct (inspect c.1 w) as [[p|pair]|stamp i resident].
  Qed.

  Lemma step_free c w slot after :
    insertion_step c w (Returned (inr (Some slot))) after -> available (table after) slot.
  Proof.
    rewrite /insertion_step. destruct (inspect_slot c w) as [d|stamp i resident] eqn:Hplan.
    - intros [He ->]. injection He as <-. by eapply selected_free.
    - rewrite chain_returned. intros (b & mid & _ & He & _).
      destruct b; first discriminate. rewrite /review in He.
      by destruct (current_entry m SetTable x mid stamp i resident).
  Qed.

  Lemma candidate_selected c w stamp i resident :
    inspect_slot c w = Compare stamp i resident ->
    inspect c.1 w = CompareResident stamp i resident.
  Proof.
    rewrite /inspect_slot. destruct (bucket_index (table w) (bucket c.1)); try discriminate.
    by destruct (inspect c.1 w) as [[p|pair]|stamp' i' r]; congruence.
  Qed.

  Lemma direct_at c w d :
    inspect_slot c w = Direct d -> effect_at (insertion_step c) w (Returned d) w.
  Proof. intros Hplan out after. by rewrite /insertion_step Hplan. Qed.

  Lemma compare_at c w stamp i resident b mid after :
    inspect_slot c w = Compare stamp i resident ->
    effect_at (compare resident) w (Returned b) mid ->
    (forall final, release_key m resident None mid final <-> final = after) ->
    effect_at (insertion_step c) w (Returned (review c stamp i resident b after)) after.
  Proof.
    intros Hplan Hcmp Hdrop out final. rewrite /insertion_step Hplan.
    apply (chain_success_at _ _ b w after).
    - apply (cleanup_at _ _ _ _ _ mid); done.
    - by intros.
  Qed.

  Lemma comparison_failed c w stamp i resident e mid after :
    inspect_slot c w = Compare stamp i resident ->
    effect_at (compare resident) w (Raised e) mid ->
    (forall final, release_key m resident (Some e) mid final <-> final = after) ->
    effect_at (insertion_step c) w (Raised e) after.
  Proof.
    intros Hplan Hcmp Hdrop out final. rewrite /insertion_step Hplan.
    apply (chain_error_at _ _ e w after).
    apply (cleanup_at _ _ _ _ _ mid); done.
  Qed.

  Variable valid : W -> O -> Prop.
  Definition active := reached insertion_step start (λ w, valid w x).
  Definition inspected c stamp i resident b w :=
    exists original, active c original /\
      inspect_slot c original = Compare stamp i resident /\
      test resident original (Returned b) w.

  Lemma step_valid c w next mid :
    collision_safe m SetTable x key valid -> valid w x ->
    insertion_step c w (Returned next) mid -> valid mid x.
  Proof.
    intros Hsafe Hvalid. rewrite /insertion_step.
    destruct (inspect_slot c w) as [d|stamp i resident] eqn:Hplan.
    - by intros [_ ->].
    - rewrite chain_returned. intros (b & last & Htest & _ & ->).
      eapply Hsafe; [exact Hvalid|exact (candidate_selected _ _ _ _ _ Hplan)|exact Htest].
  Qed.

  Lemma active_valid c w :
    collision_safe m SetTable x key valid -> active c w -> valid w x.
  Proof.
    intros Hsafe Hactive. induction Hactive; first done.
    eapply step_valid; eassumption.
  Qed.

  Lemma search_free w slot after :
    collision_safe m SetTable x key valid -> valid w x ->
    search w (Returned (Some slot)) after -> valid after x /\ available (table after) slot.
  Proof.
    intros Hsafe Hvalid Hsearch.
    destruct (final_step insertion_step start (λ w, valid w x) w _ after Hvalid Hsearch)
      as (c & mid & Hreach & Hstep).
    split; last exact (step_free _ _ _ _ Hstep).
    exact (step_valid _ _ _ _ Hsafe (active_valid _ _ Hsafe Hreach) Hstep).
  Qed.
End Search.
