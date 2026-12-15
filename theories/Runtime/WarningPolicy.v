From Stdlib Require Import List Bool ZArith.
From SnakeEyes.Runtime Require Import Result Effects Errors.
Import ListNotations.
Local Open Scope Z_scope.

Inductive action := Ignore | AsError | Always | ByLine | Once | ByModule | Unknown.
Inductive table (O : Type) := LocalTable (obj : O) | GlobalOnce.
Arguments LocalTable {O} _.
Arguments GlobalOnce {O}.

Record origin (O : Type) := Origin {
  filename : O;
  line : Z;
  module_name : O;
  registry : option O
}.
Arguments Origin {O} _ _ _ _.
Arguments filename {O} _.
Arguments line {O} _.
Arguments module_name {O} _.
Arguments registry {O} _.

Record notice (O : Type) := Notice {
  category : O;
  message : O;
  warning : O;
  location : origin O
}.
Arguments Notice {O} _ _ _ _.
Arguments category {O} _.
Arguments message {O} _.
Arguments warning {O} _.
Arguments location {O} _.

(* CPython 3.13 uses a two-item secondary key for both "once" and
   "module". None here omits the line number altogether. *)
Definition key (O : Type) := (O * O * option Z)%type.
Definition by_line {O} (n : notice O) : key O :=
  (message n, category n, Some (line (location n))).
Definition shared {O} (n : notice O) : key O := (message n, category n, None).

(* The filter lookup can call arbitrary Python code. A known list of
   stable predicates additionally determines its answer on success. *)
Record rule (O : Type) := Rule {
  choice : action;
  match_message : O -> bool;
  match_category : O -> bool;
  match_module : O -> bool;
  match_line : Z
}.
Arguments Rule {O} _ _ _ _ _.
Arguments choice {O} _.
Arguments match_message {O} _.
Arguments match_category {O} _.
Arguments match_module {O} _.
Arguments match_line {O} _.

Definition matches {O} (n : notice O) (r : rule O) :=
  match_message r (message n) && match_module r (module_name (location n)) &&
  match_category r (category n) &&
  ((match_line r =? 0) || (match_line r =? line (location n))).

Fixpoint first_match {O} (n : notice O) rules fallback :=
  match rules with
  | [] => fallback
  | r :: rest => if matches n r then choice r else first_match n rest fallback
  end.

Record warning_policy (W O E : Type) := {
  errors : error_model W O E;
  (* A probe checks the filter version and clears stale entries.
     The flag requests insertion when the key was missing. *)
  probe : table O -> key O -> bool -> effect W bool E;
  insert : O -> key O -> effect W unit E;
  known_filters : W -> option (list (rule O) * action);
  lookup : notice O -> effect W action E;
  show_warning : notice O -> effect W unit E;
  unrecognized : notice O -> W -> E -> W -> Prop
}.
Arguments errors {W O E} _.
Arguments probe {W O E} _.
Arguments insert {W O E} _.
Arguments known_filters {W O E} _.
Arguments lookup {W O E} _.
Arguments show_warning {W O E} _.
Arguments unrecognized {W O E} _.

Section Policy.
  Context {W O E : Type}.
  Variable model : warning_policy W O E.
  Variable n : notice O.
  Let reg := registry (location n).

  Definition select : effect W action E :=
    fun w out after => lookup model n w out after /\
      match known_filters model w, out with
      | Some (rules, fallback), Returned a => a = first_match n rules fallback
      | _, _ => True
      end.

  Definition seen :=
    match reg with
    | None => succeed false
    | Some obj => probe model (LocalTable obj) (by_line n) false
    end.

  Definition remember :=
    match reg with
    | None => succeed tt
    | Some obj => insert model obj (by_line n)
    end.

  Definition show_once target :=
    chain (probe model target (shared n) true)
      (fun old => if old then succeed tt else show_warning model n).

  Definition after_remember a :=
    match a, reg with
    | Once, None => show_once GlobalOnce
    | Once, Some obj | ByModule, Some obj => show_once (LocalTable obj)
    | Unknown, _ => reject (unrecognized model n)
    | _, _ => show_warning model n
    end.

  Definition apply_action a : effect W unit E :=
    match a with
    | AsError => reject (set_object (errors model) (category n) (Some (warning n)))
    | Ignore => succeed tt
    | Always => show_warning model n
    | _ => chain remember (fun _ => after_remember a)
    end.

  Definition issue :=
    chain seen (fun old => if old then succeed tt else chain select apply_action).

  Lemma first_rule w a after r rest default :
    known_filters model w = Some (r :: rest, default) ->
    matches n r = true -> select w (Returned a) after -> a = choice r.
  Proof.
    intros Hfilters Hmatch [_ H]. rewrite Hfilters in H. simpl in H.
    now rewrite Hmatch in H.
  Qed.

  Lemma already_seen w out after :
    (forall result ready, seen w result ready -> result = Returned true) ->
    issue w out after -> out = Returned tt /\ seen w (Returned true) after.
  Proof.
    intros Hold [result [ready [Hseen H]]]. pose proof (Hold _ _ Hseen) as Heq. subst result.
    destruct H as [-> ->]. auto.
  Qed.

  Lemma promoted w out after :
    apply_action AsError w out after ->
    exists e, out = Raised e /\
      set_object (errors model) (category n) (Some (warning n)) w e after.
  Proof. auto. Qed.

  Lemma no_registry_module w out after :
    reg = None -> apply_action ByModule w out after -> show_warning model n w out after.
  Proof.
    intros Hreg [result [mid [Hfirst Hrest]]].
    unfold remember in Hfirst. rewrite Hreg in Hfirst.
    destruct Hfirst as [-> ->]. unfold after_remember in Hrest. now rewrite Hreg in Hrest.
  Qed.

  Lemma shared_registry obj :
    reg = Some obj -> apply_action Once = apply_action ByModule.
  Proof.
    intros Hreg. unfold apply_action, after_remember. now rewrite Hreg.
  Qed.
End Policy.
