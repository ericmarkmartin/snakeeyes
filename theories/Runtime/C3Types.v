From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects C3 ClassOrder Result Effects TypeInfo TypeSpec.

Section Creation.
  Context {W P E : Type} `{Countable Id}.
  Variable model : creation_model W Id P E.
  Variable heap : W -> object_heap Id.
  Local Notation suffix := (mro_tail (types model)).

  (* Optional evidence for this request. Default linearization is a
     property of the installed class. Its bases and the orders read
     from the parents must still agree with the caller's snapshots
     after arbitrary preparation and installation callbacks. *)
  Definition installs_default how req w (bases : list Id) :=
    forall mid plan cls after,
      prepare model how req w (Returned plan) mid ->
      install model req plan mid (Returned cls) after ->
      base_list model req mid = Some bases /\
      default_order (heap after) (suffix after) cls (declared_base_list model after cls) /\
      (forall b, b ∈ bases -> suffix w b = suffix after b).

  Variable last alignment : Z.

  Lemma created_default how req w bases cls after :
    installs_default how req w bases ->
    create model last alignment how req w (Returned cls) after ->
    usable (types model) after cls /\ heap_type (types model) after cls = true /\
    default_order (heap after) (suffix after) cls bases /\
    c3_tail (suffix w) bases = Some (suffix after cls).
  Proof.
    intros Hdefault Hcreate. rewrite /create chain_returned in Hcreate.
    destruct Hcreate as (plan & mid & Hprep & (_ & Hbases & _) & Hinstall &
      Hready & Hheap & _ & _ & Hdecl & _).
    destruct (Hdefault _ _ _ _ Hprep Hinstall) as (Hbase & Horder & Hparents).
    rewrite Hbase in Hbases. injection Hbases as Hplan. rewrite Hdecl -Hplan in Horder.
    split; first done. split; first done. split; first done.
    rewrite (c3_tail_agree _ _ _ Hparents). exact (order_computed Horder).
  Qed.

  Lemma creation_conflict how req w bases out after :
    installs_default how req w bases ->
    c3_tail (suffix w) bases = None ->
    create model last alignment how req w out after -> exists e, out = Raised e.
  Proof.
    intros Hdefault Hconflict Hcreate. destruct out as [cls|e]; last by exists e.
    destruct (created_default _ _ _ _ _ _ Hdefault Hcreate) as (_ & _ & _ & Horder).
    congruence.
  Qed.
End Creation.

Section Modules.
  Context {W P E : Type} `{Countable Id}.
  Variable model : type_model W Id P E.

  Lemma c3_inherited_module h w cls bases before b after def m :
    heap_type model w cls = true ->
    default_order h (mro_tail model w) cls bases ->
    c3_tail (mro_tail model w) bases = Some (before ++ b :: after) ->
    Forall (λ x, matches model w def x = None) (cls :: before) ->
    matches model w def b = Some m ->
    find_module model (ByDefinition def) cls w = Some m.
  Proof.
    intros Hheap Horder Htail Hbefore Hmatch.
    rewrite (order_computed Horder) in Htail. injection Htail as Htail.
    rewrite /find_module Hheap Htail. exact (first_in_order _ _ _ _ _ _ _ Hbefore Hmatch).
  Qed.
End Modules.
