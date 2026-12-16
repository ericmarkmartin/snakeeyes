From Stdlib Require Import List Bool Arith.PeanoNat ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Text CacheProgram CacheBuilder BuilderSuccess
  RemovalProgram NamespaceProgram ModuleMetadata ExecProgram.
Require SnakeEyes.Runtime.CacheScene.
Import ListNotations.

(* Reserved identities in CacheScene's closed pool. The mutable mapping
   and fields below are the interface to the primitive callbacks. *)
Definition table := CacheScene.primary.
Definition key := CacheScene.name.
Definition code := CacheScene.spec_value.
Definition module_id := CacheScene.original.
Definition dict := CacheScene.alternate.
Definition old_path := CacheScene.spec_key.
Definition new_path := CacheScene.flag_key.
Definition external := CacheScene.wait_token.
Definition temporary := CacheScene.transient.
Definition fixed := CacheScene.none_value.
Definition replace := CacheScene.replacement.
Definition initial_error := CacheScene.init_error.
Definition bad_metadata := CacheScene.flag_error.
Definition bad_delete := CacheScene.key_error.
Definition not_found := CacheScene.wait_error.

Inductive mode :=
  | Create | Present | CheckError | WriteError | CleanupError
  | BootstrapError | FixupError | CodeError | Reinstated
  | Deleted | DroppedResult | AfterLookup | Aliased.

Inductive event :=
  | NameBytes (raw : text)
  | FileBytes (raw : text)
  | OpenArena
  | AuditSource (raw : text) (filename : nat)
  | ParseSource
  | EmitCode
  | RecycleArena (error : option nat)
  | InferSource (cached bootstrap : nat)
  | ClearInference (error : nat)
  | Probe (d n : nat)
  | Allocate (n : nat)
  | Insert (d n x : nat)
  | Contains (d : nat)
  | SetBuiltins (d : nat)
  | Resolve
  | Fixup (args : fields nat * nat)
  | Evaluate (co d : nat)
  | Remove (d n : nat)
  | Combine (old current : nat)
  | Diagnose (n : nat)
  | Drop (x : nat) (error : option nat).

Record stage := Stage {
  plan : mode;
  slot : CacheScene.entry;
  created : bool;
  builtins : bool;
  resolved : bool;
  history : list event
}.

Definition start k := match k with
  | Create => Stage k CacheScene.Missing false false false []
  | Present => Stage k CacheScene.Old true true false []
  | _ => Stage k CacheScene.Old true false false []
  end.
Definition emit s e := Stage (plan s) (slot s) (created s) (builtins s) (resolved s)
  (history s ++ [e]).
Definition update s next := Stage (plan s) next (created s) (builtins s) (resolved s) (history s).
Definition argument k : request nat := match k with
  | Aliased => (key,code,Some key,Some key)
  | _ => (key,code,None,None)
  end.

Definition lookup (_ : bool) (a : nat * nat) s : api_result (option nat) nat * stage :=
  (Returned (CacheScene.value (slot s)),emit s (Probe a.1 a.2)).

(* Only a release of the indicated owner can change the observed slot.
   In particular, releasing the temporary and the retained dictionary
   surround the final read on opposite sides. *)
Definition release x err s :=
  let next := match plan s with
    | DroppedResult => if Nat.eqb x temporary then CacheScene.New else slot s
    | AfterLookup => if Nat.eqb x dict then CacheScene.Missing else slot s
    | _ => slot s
    end in
  update (emit s (Drop x err)) next.

Definition with_release close : CacheProgram.program stage nat := {|
  mapping := λ _,table;
  exact := λ _ _,true;
  null_object := fixed;
  spec_name := CacheScene.spec_key;
  flag_name := CacheScene.flag_key;
  query := lookup;
  attribute := λ _ _ s,(Returned None,s);
  CacheProgram.evaluate := λ _ s,(Returned false,s);
  CacheProgram.invoke := λ _ s,(Raised initial_error,s);
  dispose := close;
  prune := λ _ s,s
|}.

Definition cache := with_release release.

Definition dictionary s obj :=
  if created s && Nat.eqb obj module_id then Some dict else None.

Definition allocate n s :=
  let t := emit s (Allocate n) in
  if Nat.eqb n key && negb (created s) then
    (Returned module_id,Stage (plan t) (slot t) true false (resolved t) (history t))
  else (Raised initial_error,t).
Definition assign (a : nat * nat * nat) s : api_result unit nat * stage :=
  (Returned tt,update (emit s (Insert a.1.1 a.1.2 a.2)) CacheScene.Old).

Definition with_decoder close decode contents : CacheBuilder.builder stage nat := {|
  CacheBuilder.callbacks := with_release close;
  module_dict := dictionary;
  named_dict := λ s d, if created s && Nat.eqb d dict then Some key else None;
  CacheBuilder.allocate := allocate;
  CacheBuilder.assign := assign;
  translate := decode;
  chars := contents;
  strict := λ _,true
|}.

Definition builder := with_decoder release (λ _ s,(Raised initial_error,s)) (λ _ _,None).

Lemma initializes : CacheBuilder.initializes builder.
Proof.
  intros n s obj u. change (CacheBuilder.allocate builder) with allocate.
  unfold allocate. destruct (_ && _) eqn:Htest; last discriminate.
  apply andb_true_iff in Htest as [Hkey _]. apply Nat.eqb_eq in Hkey.
  subst n. intros [= <- <-]. by exists dict.
Qed.

Lemma readable : keeps_module builder.
Proof. intros d n obj s t Hfield [= <-]. exact Hfield. Qed.

Definition remove (_ : bool) (a : nat * nat) s : api_result unit nat * stage :=
  let t := emit s (Remove a.1 a.2) in
  match plan s with
  | CleanupError => (Raised bad_delete,t)
  | Reinstated => (Returned tt,update t CacheScene.New)
  | _ => (Returned tt,update t CacheScene.Missing)
  end.

Definition cleanup : RemovalProgram.callbacks stage nat := {|
  unlink := remove;
  is_missing := Nat.eqb bad_delete;
  dismiss := λ _ s,s;
  chain_error := λ old err s,(err,emit s (Combine old err))
|}.

Definition contains d s :=
  let t := emit s (Contains d) in
  match plan s with
  | CheckError => (Raised initial_error,t)
  | _ => (Returned (builtins s),t)
  end.

Definition install d s :=
  let t := emit s (SetBuiltins d) in
  match plan s with
  | WriteError | CleanupError => (Raised initial_error,t)
  | _ => (Returned tt,Stage (plan t) (slot t) (created t) true (resolved t) (history t))
  end.

Definition with_builder b : NamespaceProgram.callbacks stage nat := {|
  NamespaceProgram.cache := b;
  NamespaceProgram.cleanup := cleanup;
  test := contains;
  write := install
|}.

Definition initialize := with_builder builder.

Definition bootstrap s :=
  let t := emit s Resolve in
  let u := Stage (plan t) (slot t) (created t) (builtins t) true (history t) in
  match plan s with
  | BootstrapError => (Raised bad_metadata,u)
  | _ => (Returned external,u)
  end.

Definition fixup args s :=
  let t := emit s (Fixup args) in
  match plan s with
  | FixupError => (Raised bad_metadata,t)
  | _ => (Returned fixed,t)
  end.

Definition evaluate (a : nat * nat) s :=
  let t := emit s (Evaluate a.1 a.2) in
  match plan s with
  | CodeError | Reinstated => (Raised initial_error,t)
  | Deleted => (Returned temporary,update t CacheScene.Missing)
  | Aliased => (Returned key,update t CacheScene.Key)
  | AfterLookup => (Returned fixed,update t CacheScene.New)
  | _ => (Returned temporary,t)
  end.

Definition with_resolver init get : ExecProgram.callbacks stage nat := {|
  setup := init;
  file := λ s _,if resolved s then new_path else old_path;
  ExecProgram.bootstrap := get;
  ExecProgram.fixup := fixup;
  eval := evaluate;
  absent := λ n s,(not_found,emit s (Diagnose n))
|}.

Definition operations := with_resolver initialize bootstrap.
