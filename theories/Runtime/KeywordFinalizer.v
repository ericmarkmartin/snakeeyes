From Stdlib Require Import List ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text Indexed ParseArgs ParseKeywords
  ParseUnits SparsePinned KeywordCode KeywordScan KeywordEvaluate.

(* The positional exporter, predicate, a replacement value and two
   exception objects are distinct identities in a finite heap. *)
Definition exporter := 1.
Definition predicate := 2.
Definition replacement := 3.
Definition type_error := 4.
Definition comparison_error := 5.
Definition tuple := 6.
Definition dictionary := 7.
Definition x_name := [120%Z].
Definition y_name := [121%Z].
Definition z_name := [122%Z].
Definition extra_name := [111%Z;116%Z;104%Z;101%Z;114%Z].

Inductive change := Add | Clear | Duplicate | Unknown | NonString | Probe.
Inductive phase := Attached | Detached | Finalized.
Inductive reason := Invalid | Unexpected | BadKey | Repeated | Other.
Inductive event :=
  | Acquire
  | LookupKey (key : text)
  | Truth
  | StoreFlag
  | Drop (x : nat)
  | Finalize
  | Compare
  | Report (why : reason)
  | Release.

Record world := World { mode : change; stage : phase; history : list event }.
Definition start how := World how Attached [].
Definition note event w := World (mode w) (stage w) (event :: history w).
Definition move next w := World (mode w) next (history w).

Definition extra : keywords nat := [(Some extra_name,replacement)].
Definition entries how current : keywords nat :=
  let before := match how with Add => [] | _ => extra end in
  match current with
  | Attached => before ++ [(Some z_name,predicate)]
  | Detached => before
  | Finalized =>
      match how with
      | Add | Duplicate => [(Some x_name,replacement)]
      | Clear => []
      | Unknown => extra
      | NonString | Probe => [(None,replacement)]
      end
  end.
Definition rows w := entries (mode w) (stage w).
Definition count how := length (rows (start how)).
Definition task how := compile limits sparse_names [exporter] (count how).

(* A key installed by the finalizer can raise during the x comparison.
   Other keys have ordinary inert equality for these names. *)
Definition lookup key w : api_result (option nat) nat * world :=
  let seen := note (LookupKey key) w in
  match mode w,stage w with
  | Probe,Finalized =>
      if bool_decide (key = x_name)
      then (Raised comparison_error,note Compare seen)
      else (Returned (take_named key (rows w)).1,seen)
  | _,_ => (Returned (take_named key (rows w)).1,seen)
  end.

Definition remove x (_ : option nat) w :=
  let dropped := note (Drop x) w in
  match stage w with
  | Detached =>
      if Nat.eqb x predicate then note Finalize (move Finalized dropped) else dropped
  | _ => dropped
  end.

Definition classify why w :=
  match why with
  | Problem DuplicateArgument => Repeated
  | Leftovers _ =>
      match rows w with
      | [] => Invalid
      | (None,_) :: _ => BadKey
      | _ => Unexpected
      end
  | _ => Other
  end.
Definition reject why w := (type_error,note (Report (classify why w)) w).

Inductive field := Export | Optional | Test.
Inductive value := Ticket | Pointer (x : nat) | Scalar (n : Z).
Definition Flag := Scalar 1%Z.
Definition specification : list field := [Export;Optional;Test].
Definition spelling a : text :=
  match a with Export => [115%Z;42%Z] | Optional => [79%Z] | Test => [112%Z] end.

Definition allowed a x w :=
  match a with
  | Export => x = exporter
  | Optional => True
  | Test => x = predicate /\ stage w = Attached
  end.
Definition positional x := x = exporter.

Definition convert a x w : unit_result value nat * world :=
  match a with
  | Export => (Returned (Ticket,true),note Acquire w)
  | Optional => (Returned (Pointer x,false),w)
  | Test => (Returned (Flag,false),note StoreFlag (note Truth (move Detached w)))
  end.

(* Array mutation and positional parser failures are outside this
   profile. The header reads the known tuple and the current row count. *)
Definition tuple_data : array_model world nat nat :=
  {| contents := λ kind _ obj, match kind with
      | TuplePayload => if Nat.eqb obj tuple then Some [exporter] else None
      | ListPayload => None end;
     index_failure := λ _ _ _ _, False;
     release_item := λ _ _ _, False;
     commit_list := λ _ _ _ _, False |}.
Definition model := Engine (Parser tuple_data (λ _ _ _ _, False)) spelling
  lookup remove reject convert (λ _ _ _ w, note Release w).

Definition status how : api_result unit nat :=
  match how with
  | Add => Returned tt
  | Probe => Raised comparison_error
  | _ => Raised type_error
  end.
Definition response how :=
  Answer [match how with Add => Stored Ticket | _ => Disposed Ticket end;
          Unchanged; Stored Flag] (status how).

Definition log how :=
  [Acquire; Drop exporter; LookupKey y_name; LookupKey z_name;
   Truth; StoreFlag; Drop predicate; Finalize] ++
  match how with
  | Add => []
  | Clear => [LookupKey x_name; Report Invalid; Release]
  | Duplicate => [LookupKey x_name; Drop replacement; Report Repeated; Release]
  | Unknown => [LookupKey x_name; Report Unexpected; Release]
  | NonString => [LookupKey x_name; Report BadKey; Release]
  | Probe => [LookupKey x_name; Compare; Release]
  end.
Definition finished how := World how Finalized (reverse (log how)).

Lemma enough_space how : space (task how) <= length specification.
Proof. apply enough. Qed.

Lemma inputs_valid how : admissible positional (task how).
Proof. apply compile_inputs. repeat constructor. Qed.

Lemma units_safe how :
  safe (units model) (controls model) allowed (task how) specification (start how).
Proof.
  apply checks_exact. by destruct how; vm_compute; repeat split.
Qed.

Theorem executed how :
  run model (task how) specification (start how) = (response how,finished how).
Proof. by destruct how; vm_compute. Qed.

Theorem paths how r after :
  parse (units model) (controls model) (task how) specification (start how) r after <->
    r = response how /\ after = finished how.
Proof.
  rewrite (run_exact model _ _ _ (enough_space how)) (executed how). done.
Qed.
