From Stdlib Require Import List ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects OnError Text CacheProgram
  Ledger CacheLedger StageLedger HookBody.
Import ListNotations.

Section Profile.
  Context {S : Type} `{Countable Id}.
  Local Notation give := (issued_roots Some).
  Local Notation W := (world S Id).
  Definition occurrences (xs : list Id) : gmultiset Id :=
    fold_right (λ x rs,{[+ x +]} ⊎ rs) ∅ xs.
  Definition pair_roots (out : api_result (Id * Id) Id) :=
    match out with
    | Returned (g,b) => occurrences [g;b]
    | Raised _ => ∅
    end.

  Variable p : profile S Id Id.
  Variable q : profile W Id Id.
  Record links := {
    make_list : tracks ∅ give (allocate p) (allocate q);
    capture : tracks ∅ pair_roots (context p) (context q);
    obtain : ∀ b, tracks ∅ give (fetch p b) (fetch q b);
    dispatch : ∀ a, tracks ∅ give (invoke p a) (invoke q a);
    refresh_key : ∀ name, tracks ∅ (issued_roots id) (probe p name) (probe q name);
    absent : ∀ name, tracks ∅ give (reject (missing p name)) (reject (missing q name));
    dispose : consumes (λ x,{[+ x +]}) (release p) (release q)
  }.
  Variable HallOps : links.

  Lemma track_refresh name :
    tracks ∅ give (refresh p name) (refresh q name).
  Proof.
    apply (track_chain _ (issued_roots id)); [apply (refresh_key HallOps)| |done].
    intros [x|]; [by apply track_step|apply (absent HallOps)].
  Qed.

  Lemma track_invoke args :
    tracks ∅ give (run_hook p args) (run_hook q args).
  Proof.
    apply (track_chain _ give); [apply (dispatch HallOps)| |done].
    intros x. apply (track_chain _ (issued_roots (λ _ : unit,None))).
    - apply (track_cleanup _ _ _ _ _ _ _ _ (dispose HallOps)), track_step.
      simpl. multiset_solver.
    - intros []. apply track_refresh.
    - done.
  Qed.

  Lemma track_protected name xs pair :
    tracks (pair_roots (Returned pair)) give
      (protected p name xs pair) (protected q name xs pair).
  Proof.
    destruct pair as [g b]. unfold protected, pair_roots.
    pose proof (consume_all _ _ _ (dispose HallOps)) as Hall.
    apply (track_stage give Some occurrences _ _ [g;b] occurrences _ _
      (λ f,[g;b;f]) _ _ (λ f,run_hook p (HookArgs f name g xs))
      (λ f,run_hook q (HookArgs f name g xs)) Hall Hall).
    - intros. simpl. multiset_solver.
    - done.
    - apply (obtain HallOps).
    - intros. apply track_invoke.
  Qed.

  Theorem track_name name :
    tracks ∅ give (import_name p name) (import_name q name).
  Proof.
    apply (track_chain _ give); [apply (make_list HallOps)| |done]. intros xs.
    change (give (Returned xs)) with (∅ ⊎ {[+ xs +]} : gmultiset Id).
    rewrite left_id. apply (track_scoped _ _ _ _ _ _ _ (dispose HallOps)).
    apply (track_chain _ pair_roots); [apply (capture HallOps)|apply track_protected|done].
  Qed.

  Theorem name_iff name s rs out t ts :
    import_name q name (s,rs) out (t,ts) ↔
      import_name p name s out t ∧ ts = register rs (issued Some out).
  Proof.
    have Hstep := track_name name s rs out t ts. by rewrite right_id frame_register in Hstep.
  Qed.

  Theorem track_bytes (decode : text -> effect S Id Id) (convert : text -> effect W Id Id)
      input :
    tracks ∅ give (decode input) (convert input) ->
    tracks ∅ give (import_bytes p decode input) (import_bytes q convert input).
  Proof.
    intros Hd. apply (track_chain _ give); [exact Hd| |done]. intros name.
    change (give (Returned name)) with (∅ ⊎ {[+ name +]} : gmultiset Id).
    rewrite left_id. exact (track_scoped _ _ _ _ _ _ _ (dispose HallOps) (track_name name)).
  Qed.
End Profile.
