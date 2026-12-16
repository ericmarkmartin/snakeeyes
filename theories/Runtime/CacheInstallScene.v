From Stdlib Require Import List String Bool ZArith Lia ssreflect.
From stdpp Require Import list numbers decidable.
From SnakeEyes.Runtime Require Import Result Text Metadata WideText Codecs StatefulDecode UTF8Roundtrip
  CacheProgram CacheBuilder.
Require SnakeEyes.Runtime.CacheScene.
Import ListNotations.
Local Open Scope list_scope.

(* Use the same logical object pool as the lookup scenarios. A
   reserved identity starts denoting a module at construction. *)
Inductive mode :=
  | Absent | Existing | HitRemoved | NonModule | StoredNone
  | NameAlias | TableAlias | Replaced | Evicted
  | BadInput | Recovered | LookupFailure | OutOfMemory | WriteFailure.

Inductive event :=
  | DecodeName
  | Query (direct : bool) (table : nat)
  | Construct
  | WriteEntry (table key value : nat)
  | Release (obj : nat) (err : option nat).

Record scene := Scene {
  plan : mode;
  slot : CacheScene.entry;
  built : bool;
  history : list event
}.

Definition initial k :=
  match k with
  | Absent | BadInput | Recovered | LookupFailure => CacheScene.Missing
  | Existing | HitRemoved => CacheScene.Old
  | StoredNone => CacheScene.Blocked
  | TableAlias => CacheScene.Mapping
  | NameAlias => CacheScene.Key
  | _ => CacheScene.Brief
  end.

Definition start k := Scene k (initial k) false [].
Definition step s ev next created := Scene (plan s) next created (history s ++ [ev]).
Definition emit s ev := step s ev (slot s) (built s).

Definition spelling : text :=
  Metadata.ascii "_snakeeyes_cache.m"%string ++ [243%Z;100%Z].
Definition raw : text :=
  Metadata.ascii "_snakeeyes_cache.m"%string ++ [195%Z;179%Z;100%Z].
Definition shared k := match k with NameAlias | TableAlias => true | _ => false end.
Definition encoded k := if shared k then [195%Z;184%Z] else raw.
Definition decoded_name k := if shared k then [248%Z] else spelling.
Definition invalid : text := [255%Z].
Definition input k := match k with BadInput | Recovered => invalid | _ => encoded k end.
Definition fail_bad s := match plan s with Recovered => false | _ => true end.

Definition decode (bytes : text) (s : scene) : api_result nat nat * scene :=
  let result := if bool_decide (bytes = encoded (plan s)) then Returned CacheScene.name else
    if bool_decide (bytes = invalid) then
      if fail_bad s then Raised CacheScene.type_error else Returned CacheScene.name
    else Raised CacheScene.type_error in
  (result,emit s DecodeName).

Definition direct s table :=
  if Nat.eqb table CacheScene.primary then
    match plan s with HitRemoved => false | _ => true end
  else true.

Definition probe route (args : nat * nat) s :=
  let out := match plan s with
    | LookupFailure => Raised CacheScene.key_error
    | _ => Returned (CacheScene.value (slot s))
    end in
  let next := match plan s with HitRemoved => CacheScene.Missing | _ => slot s end in
  (if Nat.eqb args.2 CacheScene.name then out else Returned None,
    step s (Query route args.1) next (built s)).

Definition can_build key s :=
  Nat.eqb key CacheScene.name && negb (built s) &&
    match plan s with OutOfMemory => false | _ => true end.

Definition build key s :=
  if can_build key s then
    (Returned CacheScene.replacement,step s Construct (slot s) true)
  else (Raised CacheScene.init_error,emit s Construct).

Definition write_slot k :=
  match k with
  | Evicted => CacheScene.Missing
  | Replaced => CacheScene.Old
  | _ => CacheScene.New
  end.

Definition write (args : nat * nat * nat) s : api_result unit nat * scene :=
  let event := WriteEntry args.1.1 args.1.2 args.2 in
  match plan s with
  | WriteFailure => (Raised CacheScene.flag_error,emit s event)
  | k => (Returned tt,step s event (write_slot k) (built s))
  end.

Definition registry s x :=
  if Nat.eqb x CacheScene.original then Some CacheScene.spec_key
  else if Nat.eqb x CacheScene.replacement && built s then Some CacheScene.alternate
  else None.

Definition named s d :=
  if Nat.eqb d CacheScene.spec_key || (Nat.eqb d CacheScene.alternate && built s)
  then Some CacheScene.name else None.

Definition lookups : program scene nat := {|
  mapping := λ _, CacheScene.primary;
  exact := direct;
  null_object := CacheScene.none_value;
  spec_name := CacheScene.spec_key;
  flag_name := CacheScene.flag_key;
  query := probe;
  attribute := λ _ _ s, (Returned None,s);
  evaluate := λ _ s, (Returned false,s);
  invoke := λ _ s, (Raised CacheScene.wait_error,s);
  dispose := λ x err s, emit s (Release x err);
  prune := λ _ s,s
|}.

Definition operations : builder scene nat := {|
  callbacks := lookups;
  module_dict := registry;
  named_dict := named;
  allocate := build;
  assign := write;
  translate := decode;
  chars := λ s x, if Nat.eqb x CacheScene.name then Some (decoded_name (plan s)) else None;
  strict := fail_bad
|}.

Lemma initialized : initializes operations.
Proof.
  intros key s x after. change (allocate operations) with build.
  unfold build, can_build. destruct (_ && _ && _) eqn:Hok; last discriminate.
  intros [= <- <-]. apply andb_true_iff in Hok as [Hkey _].
  apply andb_true_iff in Hkey as [Hkey _]. apply Nat.eqb_eq in Hkey. subst key.
  by exists CacheScene.alternate.
Qed.

Lemma valid_name k : valid_text (decoded_name k).
Proof. apply all_codepoints. unfold decoded_name. destruct (shared k); by vm_compute. Qed.

Lemma encoded_name k : encoding_matches UTF8 (decoded_name k) (encoded k).
Proof. unfold decoded_name, encoded. by destruct (shared k). Qed.

Lemma decoded : decodes operations.
Proof.
  intros bytes s x after. unfold operations. simpl. unfold decode.
  case_bool_decide as Hraw; first subst bytes.
  - intros [= <- <-]. exists (decoded_name (plan s)). split; first done.
    split; first exact (valid_name _). intros _. apply encoded_name.
  - case_bool_decide as Hbad; last discriminate. subst bytes.
    destruct (fail_bad s) eqn:Hstrict; first discriminate.
    intros [= <- <-]. exists (decoded_name (plan s)). split; first done.
    split; first exact (valid_name _). intros [Heq|Hvalid]; first congruence.
    exfalso. apply (malformed_utf8 invalid) in Hvalid; [done|done].
Qed.
