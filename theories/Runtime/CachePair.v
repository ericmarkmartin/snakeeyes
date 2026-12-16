From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram Modules
  ImportCache AddThenGet CacheProgram CacheProfile CacheBalance CacheRunner
  CacheObservation Accounted CacheBuilder CacheBuilderRun.

Section Projection.
  Context {S A : Type} `{Countable Id}.
  Local Notation W := (world S Id).

  Local Definition no_roots : gmultiset Id := ∅.

  (* Erase just the multiset of roots. All callback effects, including
     reentrancy on release, remain visible in the state and result. *)
  Definition project (f : EffectProgram.program W A Id) (s : S) :=
    let r := f (s,no_roots) in (r.1,r.2.1).

  Theorem project_ok give step f :
    implements step f -> independent f -> balance give step ->
    accounted None give step (project f).
  Proof.
    intros Hf Hsame Hbalance s rs out after. change (register rs None) with rs.
    have Hr : step (s,rs) (f (s,rs)).1 (f (s,rs)).2 by apply Hf.
    have Hcount := Hbalance (s,rs) _ _ Hr.
    destruct (Hsame (s,rs) (s,no_roots) eq_refl) as [Ht Hs].
    rewrite Hf /project (surjective_pairing (f (s,rs)).2) Hs Hcount Ht. reflexivity.
  Qed.
End Projection.

Section Pair.
  Context {S : Type} `{Countable Id}.
  Variable b : builder S Id.
  Local Notation p := (callbacks b).
  Local Notation add := (insertion b).
  Local Notation read := (profile p).
  Local Notation drop := (dispose p).

  (* Both APIs see exactly the same callback. GetModule acquires its
     own mapping occurrence around the probe. AddModuleRef borrows the
     interpreter's mapping and acquires no occurrence for that loan. *)
  Lemma common_probe d key s rs out after :
    probe read d key (s,rs) out after ↔
    probe add d key (s,rs ⊎ {[+ d +]}) out after.
  Proof.
    rewrite /probe.
    change (exact_dict read (s,rs) d) with (exact p s d).
    change (exact_dict add (s,rs ⊎ {[+ d +]}) d) with (exact p s d).
    by destruct (exact p s d).
  Qed.

  Lemma shared_lookup key s rs out after :
    let d := mapping p s in
    ImportCache.find read key (s,rs) out after ↔
    cleanup (release_value (module_ops add)) d (probe add d key)
      (s,rs ⊎ {[+ d +]}) out after.
  Proof.
    intros d. rewrite /ImportCache.find /cleanup.
    change (table read (s,rs)) with d. by setoid_rewrite common_probe.
  Qed.

  Definition current key := project (get p key).

  Lemma current_ok key : accounted None id (get_module read key) (current key).
  Proof.
    exact (project_ok id _ _ (get_ok p key) (get_independent p key) (get_balance p key)).
  Qed.

  Definition run_both input key := EffectProgram.bind (bytes b input)
    (λ x, cleanup_with drop x (current key)).

  Theorem both_ok input key :
    initializes b -> decodes b ->
    accounted None id (add_then_get add read input key) (run_both input key).
  Proof.
    intros Hinit Hdecode. apply (Accounted.bind_ok _ Some).
    - exact (bytes_ok b Hinit Hdecode input).
    - intros x. exact (Accounted.cleanup_ok drop x _ _ _ (current_ok key)).
  Qed.
End Pair.
