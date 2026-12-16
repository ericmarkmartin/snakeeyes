From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram Text Modules ImportCache
  CacheProgram CacheProfile CachePlain CacheLedger HookBody HookLedger HookFrame HookFetch.

(* The frame choice is the one at environment acquisition, after the
   empty list has been allocated. Current-frame acquisition retains the
   existing globals. Standalone acquisition can run a full import. *)
Inductive source (S Id : Type) :=
  | Current (globals : S -> Id) (builtins : Id -> EffectProgram.program S Id Id)
  | Native (standard : EffectProgram.program S Id Id)
           (new_globals : Id -> EffectProgram.program S Id Id).
Arguments Current {S Id} _ _.
Arguments Native {S Id} _ _.

Definition order {S Id} (src : source S Id) :=
  match src with Current _ _ => InFrame | Native _ _ => Standalone end.
Definition initial {S Id} (src : source S Id) (_ : unit) : EffectProgram.program S Id Id :=
  match src with Current g _ => λ s,(Returned (g s),s) | Native f _ => f end.
Definition follow {S Id} (src : source S Id) :=
  match src with Current _ f | Native _ f => f end.

Record callbacks (S Id : Type) := {
  cache_ops : CacheProgram.program S Id;
  spelling : S -> Id -> option text;
  empty_list : EffectProgram.program S Id Id;
  origin : source S Id;
  is_dict : S -> Id -> bool;
  get_item : Id -> EffectProgram.program S Id Id;
  get_attr : Id -> EffectProgram.program S Id Id;
  replace_error : Id * Id -> S -> Id * S;
  request : hook_args Id -> EffectProgram.program S Id Id;
  missing_key : Id -> S -> Id * S
}.
Arguments cache_ops {S Id} _.
Arguments spelling {S Id} _.
Arguments empty_list {S Id} _.
Arguments origin {S Id} _.
Arguments is_dict {S Id} _.
Arguments get_item {S Id} _.
Arguments get_attr {S Id} _.
Arguments replace_error {S Id} _.
Arguments request {S Id} _.
Arguments missing_key {S Id} _.

Section Program.
  Context {S : Type} `{Countable Id}.
  Variable c : callbacks S Id.
  Local Notation p := (cache_ops c).
  Local Notation chars := (spelling c).
  Local Notation src := (origin c).
  Local Notation W := (world S Id).
  Local Notation reg := (plain p chars).
  Local Notation counted_reg := (CacheProfile.profile p).
  Local Notation drop := (release_value (module_ops reg)).
  Local Notation dec := (release_value (module_ops counted_reg)).
  Local Notation answer f := (observe Some f (λ _,None)).

  Definition public : HookBody.profile S Id Id := {|
    allocate := related (empty_list c);
    context := acquire (order src) drop (related (initial src tt)) (λ x,related (follow src x));
    fetch := select (is_dict c) (λ b,related (get_item c b)) (λ b,related (get_attr c b))
      (λ b e,reported (replace_error c (b,e)));
    invoke := λ a,related (request c a);
    probe := find reg;
    missing := λ name,reported (missing_key c name);
    release := drop
  |}.

  Definition counted : HookBody.profile W Id Id := {|
    allocate := answer (λ _ : unit,empty_list c) tt;
    context := acquire (order src) dec (answer (initial src) tt) (answer (follow src));
    fetch := select (λ w,is_dict c w.1) (answer (get_item c)) (answer (get_attr c))
      (λ b e,reported (counted_error (replace_error c (b,e))));
    invoke := answer (request c);
    probe := find counted_reg;
    missing := λ name,reported (counted_error (missing_key c name));
    release := dec
  |}.

  Theorem linked : links public counted.
  Proof.
    constructor.
    - exact (track_answer Some (λ _ : unit,empty_list c) tt).
    - apply (track_pair _ _ _ _ _ _ _ (consume_one p chars)).
      + exact (track_answer Some (initial src) tt).
      + intros x. exact (track_answer Some (follow src) x).
    - intros b. apply (track_select (is_dict c)).
      + exact (track_answer Some (get_item c) b).
      + exact (track_answer Some (get_attr c) b).
    - intros a. exact (track_answer Some (request c) a).
    - apply (track_find p chars).
    - intros name. exact (track_reject (missing_key c name)).
    - exact (consume_one p chars).
  Qed.
End Program.
