From Stdlib Require Import List Bool ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Objects CheckGraph CacheProgram.

(* One cache key. The same logical identity can be the key, module,
   specification, flag and wait result, or the mapping and its member. *)
Definition name := 1.
Definition original := 2.
Definition primary := 3.
Definition alternate := 4.
Definition none_value := 5.
Definition spec_key := 6.
Definition flag_key := 7.
Definition spec_value := 8.
Definition flag_value := 9.
Definition wait_token := 10.
Definition transient := 11.
Definition replacement := 12.
Definition key_error := 13.
Definition init_error := 14.
Definition flag_error := 15.
Definition type_error := 16.
Definition wait_error := 17.

Inductive mode :=
  | Empty | StoredNone | NoSpec | NoFlag | SelfTable | AllAlias
  | Swap | Remove | Reroute | BadFirst | BadSecond
  | BadSpec | BadFlag | BadTruth | BadWait.

Inductive entry := Missing | Blocked | Old | Mapping | Key | Brief | New.
Definition value (slot : entry) :=
  match slot with
  | Missing => None
  | Blocked => Some none_value
  | Old => Some original
  | Mapping => Some primary
  | Key => Some name
  | Brief => Some transient
  | New => Some replacement
  end.

Inductive event :=
  | Read (direct : bool) (table : nat)
  | Spec (obj : nat)
  | Flag (obj : nat)
  | Truth (obj : nat)
  | Wait (key : nat)
  | Release (obj : nat) (err : option nat)
  | Trim (err : nat).

Record scene := Scene {
  policy : mode;
  installed : entry;
  read_once : bool;
  redirected : bool;
  history : list event
}.

Definition initial k :=
  match k with
  | Empty | BadFirst => Missing
  | StoredNone => Blocked
  | SelfTable => Mapping
  | AllAlias => Key
  | _ => Old
  end.
Definition start k := Scene k (initial k) false false [].
Definition current s := if redirected s then alternate else primary.
Definition emit s ev :=
  let next := match ev with
    | Read _ _ => match policy s with
        | Reroute => New
        | BadSecond => if read_once s then Missing else installed s
        | _ => installed s
        end
    | Release x _ =>
        match policy s with
        | Swap | BadWait =>
            if Nat.eqb x flag_value then Brief else
            if Nat.eqb x spec_value then Old else
            if Nat.eqb x wait_token then New else installed s
        | BadTruth => if Nat.eqb x flag_value then Brief else installed s
        | _ => installed s
        end
    | Truth _ => match policy s with Remove => Missing | _ => installed s end
    | Wait _ => match policy s with BadWait => Missing | _ => installed s end
    | _ => installed s
    end in
  let seen := match ev with Read _ _ => true | _ => read_once s end in
  let moved := match ev, policy s with Read _ _, Reroute => true | _, _ => redirected s end in
  Scene (policy s) next seen moved (history s ++ [ev]).

(* The current entry is observed before the callback can change the
   interpreter's stored mapping. Subsequent reads select the new route. *)
Definition inspect_table direct (args : nat * nat) s :=
  let reply := match policy s with
    | BadFirst => Raised key_error
    | BadSecond => if read_once s then Raised key_error else Returned (value (installed s))
    | _ => Returned (value (installed s))
    end in
  (if Nat.eqb args.2 name then reply else Returned None, emit s (Read direct args.1)).

Definition read_spec k :=
  match k with
  | BadSpec => Raised init_error
  | NoFlag | BadFlag | Swap | Remove | BadWait | BadTruth => Returned (Some spec_value)
  | AllAlias => Returned (Some name)
  | _ => Returned None
  end.

Definition read_flag k :=
  match k with
  | NoFlag => Returned None
  | BadFlag => Raised flag_error
  | AllAlias => Returned (Some name)
  | _ => Returned (Some flag_value)
  end.

Definition inspect_field key x s :=
  if Nat.eqb key spec_key then (read_spec (policy s),emit s (Spec x))
  else (read_flag (policy s),emit s (Flag x)).

Definition test x s :=
  (match policy s with
   | BadTruth => Raised type_error
   | Remove => Returned false
   | _ => Returned true
   end,emit s (Truth x)).

Definition helper key s :=
  (match policy s with
   | BadWait => Raised wait_error
   | AllAlias => Returned name
   | _ => Returned wait_token
   end,emit s (Wait key)).

Definition callbacks : program scene nat := {|
  mapping := current;
  exact := λ _ d, Nat.eqb d primary;
  null_object := none_value;
  spec_name := spec_key;
  flag_name := flag_key;
  query := inspect_table;
  attribute := inspect_field;
  evaluate := test;
  invoke := helper;
  dispose := λ x err s, emit s (Release x err);
  prune := λ e s, emit s (Trim e)
|}.

Definition pool : object_heap nat :=
  <[0 := Some (ObjectRecord 0 (ClassBases []) ∅ [])]>
    (gset_to_gmap (Some (ObjectRecord 0 Ordinary ∅ []))
      ({[name;original;primary;alternate;none_value;spec_key;flag_key;spec_value;
         flag_value;wait_token;transient;replacement;key_error;init_error;flag_error;
         type_error;wait_error]} : gset nat)).

Lemma closed_pool : heap_closed pool.
Proof. apply check_closed_exact. by vm_compute. Qed.

Lemma live_name : live pool name.
Proof. apply check_live_exact. by vm_compute. Qed.
