From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects ClassOrder
  CheckGraph Lookup LookupProgram.

(* A failed hash callback writes a marker before raising. The marker
   aliases its own key. A later read can observe that mutation even
   after the proxy has cleared the callback's exception. *)
Inductive obj :=
    | Meta | KeyErrorType | DerivedType | OtherType | MissingError | CallbackError
    | OtherError | Dictionary | View | Custom | CustomView | KeyRaise
    | OtherRaise | Marker | Absent | Exhaust | NoMemory.

Global Instance obj_decision : EqDecision obj.
Proof. solve_decision. Defined.

Global Instance obj_countable : Countable obj.
Proof.
  refine (inj_countable' (λ x, match x with
    | Meta => 0 | KeyErrorType => 1 | DerivedType => 2 | OtherType => 3
    | MissingError => 4 | CallbackError => 5 | OtherError => 6 | Dictionary => 7
    | View => 8 | Custom => 9 | CustomView => 10 | KeyRaise => 11
    | OtherRaise => 12 | Marker => 13 | Absent => 14 | Exhaust => 15
    | NoMemory => 16 end)
    (λ i, match i with
    | 0 => Meta | 1 => KeyErrorType | 2 => DerivedType | 3 => OtherType
    | 4 => MissingError | 5 => CallbackError | 6 => OtherError | 7 => Dictionary
    | 8 => View | 9 => Custom | 10 => CustomView | 11 => KeyRaise
    | 12 => OtherRaise | 13 => Marker | 14 => Absent | 15 => Exhaust
    | _ => NoMemory end) _).
  by intros [].
Defined.

Definition reserved : list obj :=
  [Meta; KeyErrorType; DerivedType; OtherType; MissingError; CallbackError;
   OtherError; Dictionary; View; Custom; CustomView; KeyRaise;
   OtherRaise; Marker; Absent; Exhaust; NoMemory].

Definition order x := match x with DerivedType => [KeyErrorType] | _ => [] end.
Definition descriptor x :=
  match x with
  | Meta | KeyErrorType | DerivedType | OtherType => ObjectRecord Meta (ClassBases (order x)) ∅ []
  | MissingError => ObjectRecord KeyErrorType Ordinary ∅ []
  | CallbackError => ObjectRecord DerivedType Ordinary ∅ []
  | OtherError | NoMemory => ObjectRecord OtherType Ordinary ∅ []
  | View => ObjectRecord Meta Ordinary ∅ [Dictionary]
  | CustomView => ObjectRecord Meta Ordinary ∅ [Custom]
  | Dictionary => ObjectRecord Meta Ordinary ∅ [Marker]
  | _ => ObjectRecord Meta Ordinary ∅ []
  end.
Definition pool : object_heap obj :=
  list_to_map ((λ x, (x,Some (descriptor x))) <$> reserved).

Lemma reserved_live x : live pool x.
Proof. apply check_live_exact. destruct x; vm_compute; reflexivity. Qed.

Lemma pool_closed : heap_closed pool.
Proof. apply check_closed_exact. vm_compute. reflexivity. Qed.

Lemma pool_at x : object_at pool x (descriptor x).
Proof. destruct x; vm_compute; reflexivity. Qed.

Lemma callback_order : default_order pool order DerivedType [KeyErrorType].
Proof.
  constructor.
  - exists (descriptor DerivedType). split; [apply pool_at|done].
  - vm_compute. reflexivity.
  - constructor; [|constructor; [|constructor]]; apply check_class_exact; vm_compute; reflexivity.
  - repeat constructor; set_solver.
Qed.

Inductive event :=
| Hash (key : obj) | InsertMarker | Construct (key : obj)
| Clear (e : obj) | Report (e : obj) | Release (value : obj) | CustomRead (key : obj).
Definition world := list event.

Fixpoint visible (w : world) :=
  match w with
  | [] => false
  | InsertMarker :: _ => true
  | _ :: rest => visible rest
  end.

Definition source (_ : world) x :=
  match x with View => Some Dictionary | CustomView => Some Custom | _ => None end.

Lemma source_edge w x y :
  source w x = Some y -> ∃ d, object_at pool x d /\ strong_edge d y.
Proof.
  destruct x; try discriminate; intros [= <-];
    (eexists; split; [apply pool_at|right; right; left; by left]).
Qed.

Definition probe_key (a : obj * obj) w : api_result (option obj) obj * world :=
  let next := Hash a.2 :: w in
  match a.2 with
  | KeyRaise => (Raised CallbackError, InsertMarker :: next)
  | OtherRaise => (Raised OtherError, InsertMarker :: next)
  | Marker => (Returned (if visible w then Some Marker else None), next)
  | _ => (Returned None, next)
  end.

Definition make_error (a : obj * obj) (w : world) :=
  (match a.2 with Exhaust => NoMemory | _ => MissingError end, Construct a.2 :: w).

Definition fallback kind (a : obj * obj) w : api_result obj obj * world :=
  match kind,a.1 with
  | Item,Custom => (Returned a.2, CustomRead a.2 :: w)
  | _,_ => (Raised OtherError, w)
  end.

Definition key_error kind e :=
  match kind with
  | Attribute => false
  | Item => let cls := class_id (descriptor e) in bool_decide (KeyErrorType ∈ cls :: order cls)
  end.

Definition program : lookup_program world obj obj := {|
  target := source;
  exact _ x := match x with Dictionary => true | _ => false end;
  probe := probe_key;
  fault := make_error;
  slot := fallback;
  matches := key_error;
  clear e w := Clear e :: w;
  release v w := Release v :: w;
  notify e w := Report e :: w
|}.

Definition inserted k w := InsertMarker :: Hash k :: w.
Definition cleared w := Clear CallbackError :: inserted KeyRaise w.
Definition reported w := Report CallbackError :: inserted KeyRaise w.

Lemma callback_from_class :
  class_id (descriptor CallbackError) = DerivedType /\
  DerivedType ≠ KeyErrorType /\ key_error Item CallbackError = true.
Proof. repeat split; done. Qed.

Lemma callback_paths w :
  read program View KeyRaise w = (Raised CallbackError,inserted KeyRaise w) /\
  optional program Dictionary KeyRaise w = (Raised CallbackError,inserted KeyRaise w) /\
  optional program View KeyRaise w = (Returned None,cleared w) /\
  check program Propagate Dictionary KeyRaise w = (Raised CallbackError,inserted KeyRaise w) /\
  check program Propagate View KeyRaise w = (Returned false,cleared w) /\
  check program ReportUnraisable Dictionary KeyRaise w = (Returned false,reported w) /\
  check program ReportUnraisable View KeyRaise w = (Returned false,cleared w).
Proof. by repeat split. Qed.

Lemma marker_paths w :
  optional program View Marker (cleared w) = (Returned (Some Marker), Hash Marker :: cleared w) /\
  optional program Dictionary Marker (reported w) = (Returned (Some Marker), Hash Marker :: reported w) /\
  check program Propagate View Marker (cleared w) =
    (Returned true, Release Marker :: Hash Marker :: cleared w).
Proof. by repeat split. Qed.

Lemma error_paths w :
  optional program View OtherRaise w = (Raised OtherError,inserted OtherRaise w) /\
  optional program View Exhaust w = (Raised NoMemory,Construct Exhaust :: Hash Exhaust :: w) /\
  optional program Dictionary Exhaust w = (Returned None,Hash Exhaust :: w) /\
  optional program View Absent w =
    (Returned None, Clear MissingError :: Construct Absent :: Hash Absent :: w) /\
  optional program CustomView KeyRaise w = (Returned (Some KeyRaise),CustomRead KeyRaise :: w).
Proof. by repeat split. Qed.
