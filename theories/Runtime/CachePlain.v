From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram Modules
  Text ImportCache OptionalScope CacheAccess CacheConfirmation CacheProgram CacheSurface
  CacheProfile CacheBalance CacheRunner.

(* The state of callbacks is public. A binding may maintain its own
   multiset of outstanding roots, including short-lived Py_NewRef
   occurrences that have no effect on this interface. *)
Section Plain.
  Context {S : Type} `{Countable Id}.
  Variable p : CacheProgram.program S Id.
  Variable chars : S -> Id -> option text.
  Local Notation W := (world S Id).
  Local Notation run A := (EffectProgram.program W A Id).

  Definition plain_surface : surface S S Id :=
    Surface id (λ route a, related (query p route a))
      (λ attr x, related (attribute p attr x)) (λ x, related (evaluate p x))
      (λ name, related (invoke p name)) (dispose p) (prune p) chars.

  Definition plain := CacheSurface.profile p plain_surface.
  Local Notation release := (release_value (module_ops plain)).

  Definition projects {A} (code : run A) (step : effect S A Id) :=
    ∀ s rs, effect_at step s (code (s,rs)).1 (code (s,rs)).2.1.

  Lemma returns {A} (x : A) : projects (ret x) (succeed x).
  Proof. by intros s rs out after. Qed.

  Lemma answered {A B} item (read : A -> S -> api_result B Id * S) save a :
    projects (reply item read save a) (related (read a)).
  Proof. by intros s rs out after. Qed.

  Lemma sequence {A B} (f : run A) (k : A -> run B) first next :
    projects f first -> (∀ a, projects (k a) (next a)) ->
    projects (EffectProgram.bind f k) (chain first next).
  Proof.
    intros Hf Hk s rs. specialize (Hf s rs).
    unfold EffectProgram.bind. destruct (f (s,rs)) as [[x|e] [mid ms]]; simpl in Hf.
    - exact (chain_success_at _ _ _ _ _ _ _ Hf (Hk x mid ms)).
    - exact (chain_error_at _ _ _ _ _ Hf).
  Qed.

  Lemma dispose_after {A} x (f : run A) step :
    projects f step ->
    projects (cleanup_with (released p) x f) (cleanup release x step).
  Proof.
    intros Hf s rs. apply (cleanup_at _ _ _ _ _ _ _ (Hf s rs)). by intros after.
  Qed.

  Lemma find_plain name : projects (read p name) (find plain name).
  Proof.
    intros s rs. set d := mapping p s.
    unfold read. apply (find_at plain name s _ (query p (exact p s d) (d,name) s).2 _);
      last by intros after.
    unfold probe_at. change (exact_dict plain s (table plain s)) with (exact p s d).
    unfold d. cbn [fst]. destruct (exact p s (mapping p s)); by intros out after.
  Qed.

  Lemma maybe_plain acquire body get use :
    projects get acquire -> (∀ x, projects (use x) (body x)) ->
    projects (maybe p get use) (optional_scope release acquire body false).
  Proof.
    intros Hget Huse. apply sequence; first done.
    intros [x|]; [apply dispose_after, Huse|apply returns].
  Qed.

  Lemma test_plain old : projects (test_spec p old) (initializing plain old).
  Proof.
    rewrite scoped_initializing. apply maybe_plain.
    - apply answered.
    - intros x. apply maybe_plain; [apply answered|intros y; apply answered].
  Qed.

  Lemma initialize_plain name old :
    projects (initialize p name old) (ensure_initialized plain name old).
  Proof.
    apply sequence; first apply test_plain.
    intros []; last apply returns. apply sequence; [apply answered|].
    intros x. apply dispose_after, returns.
  Qed.

  Lemma repeat_plain name old :
    projects (again p name old) (read_again plain name old).
  Proof. apply sequence; [apply initialize_plain|intros _; apply find_plain]. Qed.

  Lemma finish_plain old seen s rs out after :
    finish plain old seen s out after ↔
    out = (finish_with p old seen (s,rs)).1 ∧ after = (finish_with p old seen (s,rs)).2.1.
  Proof.
    destruct seen as [[x|]|e]; [|done|].
    - rewrite /finish /CacheStatus.retirement /finish_with.
      change (same plain x old) with (same (profile p) x old).
      destruct (same (profile p) x old) as [->|Hne]; first done.
      split.
      + intros [-> (mid & -> & ->)]. done.
      + intros [-> ->]. split; first done. by exists (dispose p x None s).
    - split.
      + intros [-> (mid & -> & ->)]. done.
      + intros [-> ->]. split; first done. by exists (dispose p old (Some e) s).
  Qed.

  Lemma confirm_plain name old :
    projects (confirm_with p name old) (confirm plain name old).
  Proof.
    intros s rs out after.
    rewrite finish_exact /confirm_with. pose proof (repeat_plain name old s rs) as Hr.
    destruct (again p name old (s,rs)) as [seen [mid ms]]. simpl in Hr.
    split.
    - intros (r & state & Hcall & Hfinish).
      apply Hr in Hcall as [-> ->]. by apply (finish_plain old seen mid ms).
    - intros Hanswer. exists seen,mid. split; first by apply Hr.
      by apply (finish_plain old seen mid ms).
  Qed.

  Theorem get_plain name : projects (get p name) (get_module plain name).
  Proof.
    apply sequence; first apply find_plain. intros [x|]; last apply returns.
    change (same plain x (none_value (module_ops plain)))
      with (same (profile p) x (null_object p)).
    destruct (same (profile p) x (null_object p)); [apply returns|apply confirm_plain].
  Qed.

  (* The ordinary ledger can be hidden at a lookup boundary and
     reconstructed for any initial set of owners, including aliases. *)
  Theorem lookup_iff name s rs out after :
    get_module plain name s out after ↔
    get_module (profile p) name (s,rs) out (after,register rs (issued id out)).
  Proof.
    pose proof (get_ok p name (s,rs)) as Hrun.
    have Hstep : get_module (profile p) name (s,rs)
      (get p name (s,rs)).1 (get p name (s,rs)).2 by apply Hrun.
    have Hroots := get_balance p name _ _ _ Hstep.
    rewrite (get_plain name s rs) Hrun.
    destruct (get p name (s,rs)) as [r [last roots]]. simpl in *.
    subst roots. split; first by intros [-> ->]. by intros [-> [= ->]].
  Qed.
End Plain.
