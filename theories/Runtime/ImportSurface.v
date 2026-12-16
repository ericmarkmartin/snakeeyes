From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram Mutation Text ImportCache
  RelativeNames ImportLevel CacheProgram CacheProfile CachePlain.

(* An executable client can supply its own callback state, history and
   name table. The audit callback includes acquisition of search paths. *)
Record callbacks (S Id : Type) := {
  cache_ops : CacheProgram.program S Id;
  spelling : S -> Id -> option text;
  notify : Id -> S -> api_result unit Id * S;
  fetch : Id -> S -> api_result Id Id * S
}.
Arguments cache_ops {S Id} _.
Arguments spelling {S Id} _.
Arguments notify {S Id} _.
Arguments fetch {S Id} _.

Section Surface.
  Context {W Id : Type}.
  Variable m : cache W Id unit Id.
  Local Notation excluded := (λ _ _ _,False).

  (* Direct imports neither use the relative-name tables nor inspect
     a fromlist. Unused hooks have no transitions in this profile. *)
  Local Definition unused : table_model W Id Id := {|
    table_family := excluded;
    mutable_set := λ _ _,False;
    find_key := λ _ _ _,excluded;
    remove_key := λ _,excluded;
    add_key := λ _ _,excluded;
    empty_set := excluded;
    pop_key := λ _,excluded
  |}.

  Definition surface (announce : Id -> effect W unit Id) (loader : Id -> effect W Id Id)
      : importer W Id unit Id := {|
    resolution := {|
      registry := m; tables := unused;
      parent_key := initializing_key m; path_key := initializing_key m;
      equal := λ _ _,excluded; warn := λ _,excluded; failure := λ _,excluded
    |};
    audit := announce;
    find_and_load := loader;
    handle_fromlist := λ _ _,excluded
  |}.
End Surface.

Section Profile.
  Context {S : Type} `{Countable Id}.
  Variable c : callbacks S Id.
  Local Notation p := (cache_ops c).

  Definition public := surface (plain p (spelling c))
    (λ key,related (notify c key)) (λ key,related (fetch c key)).

  (* The counted execution starts after validating the name in the
     public state. CacheProfile.profile itself has no string payloads. *)
  Definition counted := surface (profile p)
    (observe (λ _,None) (notify c) (λ _,None))
    (observe Some (fetch c) (λ _,None)).

  Definition retain : Id -> effect (world S Id) Id Id :=
    observe Some (λ x s,(Returned x,s)) (λ _,None).
End Profile.
