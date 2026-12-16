From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result EffectProgram CacheProgram Accounted
  CacheBuilder CacheBuilderRun.

Section Builder.
  Context {S Id : Type}.
  Variable b : builder S Id.
  Local Notation p := (callbacks b).

  (* A mapping's insertion callback may mutate arbitrary other state.
     A successful insertion must still leave a readable module. *)
  Definition keeps_module := ∀ table name obj s t,
    is_Some (module_dict b s obj) ->
    assign b (table,name,obj) s = (Returned tt,t) ->
    is_Some (module_dict b t obj).

  Hypothesis Hinit : initializes b.
  Hypothesis Hkeep : keeps_module.

  Lemma construct_has table name s obj t :
    construct b table name s = (Returned obj,t) -> is_Some (module_dict b t obj).
  Proof.
    unfold construct,EffectProgram.bind,return_checked.
    destruct (allocate b name s) as [[x|e] u] eqn:Ha; last by discriminate.
    destruct (assign b (table,name,x) u) as [[[]|err] v] eqn:Hw; last by discriminate.
    intros [= <- <-]. refine (Hkeep _ _ _ _ _ _ Hw).
    destruct (Hinit _ _ _ _ Ha) as (d & Hd & _). by exists d.
  Qed.

  Theorem added_has name s obj t :
    added b name s = (Returned obj,t) -> is_Some (module_dict b t obj).
  Proof.
    unfold added,EffectProgram.bind,selected.
    destruct (query p (exact p s (mapping p s)) (mapping p s,name) s)
      as [[[x|]|e] u]; last by discriminate.
    - destruct (module_dict b u x) as [d|] eqn:Hd.
      + intros [= <- <-]. by exists d.
      + apply construct_has.
    - apply construct_has.
  Qed.
End Builder.
