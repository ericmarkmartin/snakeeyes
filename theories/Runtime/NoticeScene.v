From Stdlib Require Import String List ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Metadata CacheProgram CacheScene
  HookBody HookProgram NoticeProgram.
Require SnakeEyes.Runtime.HookScene SnakeEyes.Runtime.ReloadScene.

(* Share the closed object pool and frame identifiers of the reload
   scenarios. The interned "warnings" key is retained by the runtime. *)
Definition warning_key := ReloadScene.decoded.
Definition library := ReloadScene.module_object.
Definition before_hook := ReloadScene.callable_id.
Definition after_hook := ReloadScene.supplied.
Definition handler := alternate.
Definition globals_id := ReloadScene.globals_id.
Definition builtins_id := ReloadScene.builtins_id.
Definition fromlist_id := ReloadScene.fromlist_id.

Inductive mode :=
  | Ignored | Escalated | Rebound | BrokenImport | BrokenGetter | BrokenDisplay
  | InvalidBytes | Finalizer | Shared.

Inductive event :=
  | Filter | Create | ReadBuiltins | LookupHook (x : nat) | Invoke (x key : nat)
  | Read (key : nat) | LookupDisplay (obj : nat) | Display (x : nat) | Decode
  | Drop (x : nat) (err : option nat).

Inductive slot := Empty | Old | New | Library.

Record state := State {
  changed : bool;
  installed : slot;
  history : list event
}.
Definition start := State false Empty [].
Definition emit s e := State (changed s) (installed s) (history s ++ [e]).
Definition rebind s := State true (installed s) (history s).
Definition install s x := State (changed s) x (history s).

Definition display_fn k := match k with Shared => library | _ => handler end.
Definition release k x err s :=
  let t := emit s (Drop x err) in
  match k with
  | Finalizer => if Nat.eqb x handler then rebind t else t
  | _ => t
  end.

(* Only the two expected import keys can hit. Restrict the mutable
   entry to live alternatives even for arbitrary starting worlds. *)
Definition stored s :=
  match installed s with
  | Empty => None
  | Old => Some original
  | New => Some replacement
  | Library => Some library
  end.
Definition probe (a : nat * nat) s :=
  let found := if Nat.eqb a.2 warning_key then Some library
    else if Nat.eqb a.2 name then stored s else None in
  (Returned found : api_result (option nat) nat,emit s (Read a.2)).

Definition operations k : CacheProgram.program state nat := {|
  mapping := λ _,primary;
  exact := λ _ _,true;
  null_object := none_value;
  spec_name := spec_key;
  flag_name := flag_key;
  query := λ _,probe;
  attribute := λ _ _ s,(Returned None,s);
  evaluate := λ _ s,(Returned false,s);
  CacheProgram.invoke := λ _ s,(Returned none_value,s);
  dispose := release k;
  prune := λ _ s,s
|}.

Definition selected s := if changed s then after_hook else before_hook.
Definition target k x :=
  if Nat.eqb x before_hook then Old else
    match k with Shared => Library | _ => New end.

Definition dispatch k (a : hook_args nat) s :=
  let t := emit s (Invoke (function a) (key a)) in
  if Nat.eqb (key a) warning_key then
    match k with
    | BrokenImport => (Raised wait_error,t)
    | _ => (Returned library,t)
    end
  else (Returned none_value,install t (target k (function a))).

Definition hooks k : HookProgram.callbacks state nat := {|
  cache_ops := operations k;
  spelling := λ _ x,if Nat.eqb x name then Some HookScene.encoded
    else if Nat.eqb x warning_key then Some (ascii "warnings"%string) else None;
  empty_list := λ s,(Returned fromlist_id,emit s Create);
  origin := Current (λ _,globals_id) (λ _ s,(Returned builtins_id,emit s ReadBuiltins));
  is_dict := λ _ _,true;
  get_item := λ _ s,(Returned (selected s),emit s (LookupHook (selected s)));
  get_attr := λ _ s,(Raised flag_error,s);
  replace_error := λ _ s,(key_error,s);
  request := dispatch k;
  HookProgram.missing_key := λ _ s,(key_error,s)
|}.

Definition lookup k lib s :=
  (match k with BrokenGetter => Raised flag_error | _ => Returned (display_fn k) end,
   emit s (LookupDisplay lib)).
Definition display k fn s :=
  let t := emit s (Display fn) in
  match k with
  | BrokenDisplay => (Raised init_error,t)
  | Finalizer => (Returned tt,t)
  | _ => (Returned tt,rebind t)
  end.

Definition route k :=
  match k with
  | Ignored => Direct (λ s,(Returned tt,emit s Filter))
  | Escalated => Direct (λ s,(Raised key_error,emit s Filter))
  | _ => Python (lookup k) (display k)
  end.
Definition fixture k : NoticeProgram.callbacks state nat := {|
  imports := hooks k;
  decode := λ raw s,(if bool_decide (raw = HookScene.encoded)
                       then Returned name else Raised type_error,emit s Decode);
  warnings := warning_key;
  report := route k
|}.
