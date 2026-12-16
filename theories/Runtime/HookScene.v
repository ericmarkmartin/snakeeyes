From Stdlib Require Import String List ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Text Metadata CacheScene CacheProgram
  HookBody HookProgram.

(* The fixed pool is shared with the module-cache examples. A namespace
   can be a callable dictionary, its own builtins and the module key. *)
Inductive mode :=
  | Late | Alias | MissingKey | HitNone | BadHash | BadCall
  | BadItem | BadAttribute | BadGlobals | NoList
  | Standalone | NoStandard | NoFake.

Definition scope k := match k with Alias => name | _ => spec_value end.
Definition builtins k := match k with Alias => name | _ => flag_value end.
Definition callable k := match k with Alias => name | _ => wait_token end.
Definition unused k := match k with Alias => name | _ => alternate end.
Definition fromlist := transient.
Definition encoded := ascii "_snakeeyes_import_hooks.child"%string.
Definition invalid : text := [255%Z].

Inductive event :=
  | Decode | CreateList | LoadStandard | MakeGlobals (obj : nat)
  | ReadBuiltins (obj : nat) | GetItem (obj : nat) | GetAttribute (obj : nat)
  | ReplacedError (obj original : nat) | Called (args : hook_args nat)
  | Drop (obj : nat) (err : option nat) | Probe (direct : bool) (mapping key : nat)
  | Absent (key : nat).

Record state := State {
  slot : CacheScene.entry;
  history : list event
}.
Definition start := State Missing [].
Definition record s e := State (slot s) (history s ++ [e]).
Definition set s target e := State target (history s ++ [e]).

(* A successful callable return is discarded immediately. A descriptor
   can have returned a short-lived callable whose own release, later,
   changes the mapping again. *)
Definition release k x err s :=
  let ev := Drop x err in
  match k with
  | Late => if Nat.eqb x (unused k) then set s Old ev
            else if Nat.eqb x (callable k) then set s New ev
            else record s ev
  | _ => record s ev
  end.

Definition access k direct (a : nat * nat) s :=
  (match k with
   | BadHash => Raised type_error
   | _ => Returned (value (slot s))
   end,record s (Probe direct a.1 a.2)).

Definition operations k : CacheProgram.program state nat := {|
  mapping := λ _,primary;
  exact := λ _ _,true;
  null_object := none_value;
  spec_name := spec_key;
  flag_name := flag_key;
  query := access k;
  attribute := λ _ _ s,(Returned None,s);
  evaluate := λ _ s,(Returned false,s);
  CacheProgram.invoke := λ _ s,(Returned none_value,s);
  dispose := release k;
  prune := λ _ s,s
|}.

Definition create k s :=
  (match k with NoList => Raised init_error | _ => Returned fromlist end,record s CreateList).
Definition lookup_globals k g s :=
  (match k with BadGlobals => Raised key_error | _ => Returned (builtins k) end,
    record s (ReadBuiltins g)).
Definition standard k s :=
  (match k with NoStandard => Raised init_error | _ => Returned (builtins k) end,
    record s LoadStandard).
Definition fake k b s :=
  (match k with NoFake => Raised init_error | _ => Returned (scope k) end,
    record s (MakeGlobals b)).
Definition source k :=
  match k with
  | Standalone | NoStandard | NoFake => Native (standard k) (fake k)
  | _ => Current (λ _,scope k) (lookup_globals k)
  end.

Definition by_item k := match k with Late | BadAttribute | Standalone => false | _ => true end.
Definition item k b s :=
  (match k with BadItem => Raised type_error | _ => Returned (callable k) end,
    record s (GetItem b)).
Definition attr k b s :=
  (match k with BadAttribute => Raised flag_error | _ => Returned (callable k) end,
    record s (GetAttribute b)).
Definition call k a s :=
  let ev := Called a in
  match k with
  | BadCall => (Raised wait_error,set s Old ev)
  | Alias => (Returned name,set s Key ev)
  | HitNone => (Returned (unused k),set s Blocked ev)
  | Standalone => (Returned (unused k),set s Old ev)
  | _ => (Returned (unused k),record s ev)
  end.

Definition fixture k : HookProgram.callbacks state nat := {|
  cache_ops := operations k;
  spelling := λ _ x,match k with Alias | BadHash => None
    | _ => if Nat.eqb x name then Some encoded else None end;
  empty_list := create k;
  origin := source k;
  is_dict := λ _ _,by_item k;
  get_item := item k;
  get_attr := attr k;
  replace_error := λ a s,(key_error,record s (ReplacedError a.1 a.2));
  request := call k;
  missing_key := λ x s,(key_error,record s (Absent x))
|}.

Definition decode bytes s :=
  (if bool_decide (bytes = encoded) then Returned name else Raised type_error,
    record s Decode).
