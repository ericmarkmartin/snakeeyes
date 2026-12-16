From Stdlib Require Import List ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Objects CheckGraph CacheProgram CacheScene
  HookBody HookProgram HookReload ReloadProgram.
Require SnakeEyes.Runtime.HookScene.

(* An interned identifier and a freshly decoded spelling can both
   designate the same module without being the same object. *)
Definition interned := alternate.
Definition decoded := 18.
Definition module_object := 19.
Definition supplied := 20.
Definition globals_id := spec_value.
Definition builtins_id := flag_value.
Definition callable_id := wait_token.
Definition fromlist_id := transient.

Definition pool : object_heap nat :=
  let obj := Some (ObjectRecord 0 Ordinary ∅ []) in
  <[decoded:=obj]>(<[module_object:=obj]>(<[supplied:=obj]> CacheScene.pool)).

Lemma closed_pool : heap_closed pool.
Proof. apply check_closed_exact. by vm_compute. Qed.

Inductive mode :=
  | Found | Absent | Replaced | ExplicitNone | BadSpec | BadFallback
  | BadMethod | BadParent | Shared.
Inductive library := Missing | Original | Moved | Fresh | StoredNone.
Definition value slot :=
  match slot with
  | Missing => None
  | Original => Some original
  | Moved => Some replacement
  | Fresh => Some supplied
  | StoredNone => Some none_value
  end.

Inductive event :=
  | Create | ReadBuiltins | FetchHook | Import (key : nat) | Decode
  | Read (key : nat) | Spec (obj : nat) | Trim (err : nat)
  | Invoke (obj lib : nat) | Drop (obj : nat) (err : option nat).

Record state := State {
  slot : library;
  installed : bool;
  history : list event
}.
Definition emit s e := State (slot s) (installed s) (history s ++ [e]).
Definition library_at k :=
  match k with Absent | BadFallback => Missing | ExplicitNone => StoredNone | _ => Original end.
Definition start k := State (library_at k) false [].
Definition obj k := match k with Shared => original | _ => module_object end.

Definition inspect k field x s :=
  let ev := Spec x in
  if Nat.eqb field spec_key then
    match k with
    | BadSpec => (Raised init_error,emit s ev)
    | Replaced => (Returned None,State Moved (installed s) (history s ++ [ev]))
    | _ => (Returned None,emit s ev)
    end
  else (Returned (None : option nat),s).

Definition lookup k (a : nat * nat) s :=
  let item := if Nat.eqb a.2 name
    then (if installed s then Some (obj k) else None)
    else value (slot s) in
  (Returned item : api_result (option nat) nat,emit s (Read a.2)).

Definition cache k : CacheProgram.program state nat := {|
  mapping := λ _,primary;
  exact := λ _ _,true;
  null_object := none_value;
  spec_name := spec_key;
  flag_name := flag_key;
  query := λ _,lookup k;
  attribute := inspect k;
  evaluate := λ _ s,(Returned false,s);
  CacheProgram.invoke := λ _ s,(Returned none_value,s);
  dispose := λ x err s,emit s (Drop x err);
  prune := λ e s,emit s (Trim e)
|}.

Definition import_request k (args : hook_args nat) s :=
  let t := emit s (Import (key args)) in
  if Nat.eqb (key args) name then
    match k with
    | BadParent => (Raised wait_error,t)
    | _ => (Returned none_value,State (slot t) true (history t))
    end
  else
    match k with
    | BadFallback => (Raised wait_error,t)
    | _ => (Returned none_value,State Fresh (installed t) (history t))
    end.

Definition hooks k : HookProgram.callbacks state nat := {|
  cache_ops := cache k;
  spelling := λ _ x,if Nat.eqb x name then Some HookScene.encoded else
    if (Nat.eqb x interned || Nat.eqb x decoded)%bool then Some library_name else None;
  empty_list := λ s,(Returned fromlist_id,emit s Create);
  origin := Current (λ _,globals_id) (λ _ s,(Returned builtins_id,emit s ReadBuiltins));
  is_dict := λ _ _,true;
  get_item := λ _ s,(Returned callable_id,emit s FetchHook);
  get_attr := λ _ s,(Raised flag_error,s);
  replace_error := λ _ s,(key_error,s);
  request := import_request k;
  HookProgram.missing_key := λ _ s,(key_error,s)
|}.

Definition dispatch k (a : nat * nat) s :=
  let t := emit s (Invoke a.1 a.2) in
  match k with
  | ExplicitNone => (Raised flag_error,t)
  | BadMethod => (Raised type_error,State (slot t) false (history t))
  | Shared => (Returned original,State Missing false (history t))
  | _ => (Returned (obj k),t)
  end.

Definition fixture k : ReloadProgram.callbacks state nat := {|
  imports := hooks k;
  library_key := interned;
  decode := λ _ s,(Returned decoded,emit s Decode);
  reload_method := dispatch k
|}.
