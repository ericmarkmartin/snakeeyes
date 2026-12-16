From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram Modules Codecs
  Names Mutation ImportCache CacheInsertion CacheProgram CacheBuilder Accounted.

(* An executable model of insertion that projects away all reference
   bookkeeping. Its correspondence fixes the callback state and
   the exact strong occurrences on both exits. *)
Section Run.
  Context {S : Type} `{Countable Id}.
  Variable b : builder S Id.
  Local Notation p := (callbacks b).
  Local Notation m := (insertion b).
  Local Notation run A := (EffectProgram.program S A Id).
  Local Notation next := EffectProgram.bind.
  Local Notation drop := (dispose p).

  Definition construct d name := next (allocate b name)
    (λ x, return_checked drop x (assign b (d,name,x))).

  Definition replacement d name old := next (cleanup_with drop old (ret tt))
    (λ _, construct d name).

  Definition selected d name (hit : option Id) : run Id := λ s,
    match hit with
    | None => construct d name s
    | Some obj => match module_dict b s obj with
      | Some _ => (Returned obj,s)
      | None => replacement d name obj s
      end
    end.

  Definition added name : run Id := λ s,
    let d := mapping p s in
    next (query p (exact p s d) (d,name)) (selected d name) s.

  Definition bytes input := next (translate b input)
    (λ name, cleanup_with drop name (added name)).

  Hypothesis Hinit : initializes b.

  Lemma allocated name :
    accounted None Some (new_named (ops b) name) (allocate b name).
  Proof.
    intros s rs r last. rewrite (construct_exact _ _ _ _ _ Hinit).
    exact (accounted_reply Some (allocate b) name s rs r last).
  Qed.

  Lemma written d name obj :
    accounted None (λ _,None)
      (write_call (writes (names (ops b))) ItemWrite d name (Some obj))
      (assign b (d,name,obj)).
  Proof.
    intros s rs r last. rewrite assign_exact.
    exact (accounted_reply (λ _,None) (assign b) (d,name,obj) s rs r last).
  Qed.

  Lemma constructed d name :
    accounted None Some (create m d name) (construct d name).
  Proof.
    apply (Accounted.bind_ok _ Some); first apply allocated.
    intros x. rewrite set_result. exact (checked_ok drop _ _ _ (written d name x)).
  Qed.

  Lemma replaced d name old :
    accounted (Some old) Some (chain (discard m old) (λ _, create m d name))
      (replacement d name old).
  Proof.
    apply (Accounted.bind_ok _ (λ _,None)); last by intros _; apply constructed.
    exact (Accounted.cleanup_ok drop old _ _ _ (accounted_ret (λ _,None) tt)).
  Qed.

  Lemma selected_ok d name hit :
    accounted hit Some (after_probe m d name hit) (selected d name hit).
  Proof.
    destruct hit as [x|]; last exact (constructed d name).
    intros s rs r last. rewrite /after_probe /selected.
    change (Modules.modules (module_ops m) (s,register rs (Some x)) x)
      with (contents b (s,register rs (Some x)) x).
    rewrite /contents /=. destruct (module_dict b s x).
    - done.
    - exact (replaced d name x s rs r last).
  Qed.

  Lemma lookup_ok d name s :
    accounted_at None id (probe m d name) (query p (exact p s d) (d,name)) s.
  Proof.
    intros rs r last. rewrite /probe.
    change (exact_dict m (s, register rs None) d) with (exact p s d).
    destruct (exact p s d).
    - exact (accounted_reply id (query p true) (d,name) s rs r last).
    - exact (accounted_reply id (query p false) (d,name) s rs r last).
  Qed.

  Theorem added_ok name : accounted None Some (add_ref m name) (added name).
  Proof.
    intros s rs. exact (Accounted.bind_at None id Some _ _ _ _ s
      (lookup_ok (mapping p s) name s) (selected_ok (mapping p s) name) rs).
  Qed.

  Hypothesis Hdecode : decodes b.

  Lemma translated input :
    accounted None Some (decode_call (codec b) UTF8 None input) (translate b input).
  Proof.
    intros s rs r last. rewrite (decode_exact _ _ _ _ _ Hdecode).
    exact (accounted_reply Some (translate b) input s rs r last).
  Qed.

  Theorem bytes_ok input : accounted None Some (add_bytes m true input) (bytes input).
  Proof.
    apply (Accounted.bind_ok _ Some); first apply translated.
    intros name. exact (Accounted.cleanup_ok drop _ _ _ _ (added_ok name)).
  Qed.
End Run.
