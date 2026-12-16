From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Integral IntegerWidths
  IndexedInteger Conversion NumberSize NumberSizeProjection LongObservation.

(* The observation fixture uses reserved object identities. The error
   service distinguishes the provisional overflow, the caller's
   replacement and an error raised by the replacement constructor. *)
Inductive request := Clip | Replace | ConstructorRaises.
Definition error_class := 6%nat.
Definition argument choice :=
  match choice with Clip => None | Replace | ConstructorRaises => Some error_class end.
Definition allowed (_ : history) cls := cls = error_class.
Definition replacement choice :=
  match choice with ConstructorRaises => warning_id | _ => type_error_id end.
Definition install choice (_ _ : nat) (w : history) e after :=
  e = replacement choice /\ after = w.
Definition policy choice : overflow_policy history nat nat :=
  OverflowPolicy (λ e, Nat.eqb e overflow_id) (λ e, released e None) (install choice).

Definition resolved n choice : api_result Z nat :=
  match choice with
  | Clip => Returned (clip_index long_max n)
  | _ => Raised (replacement choice)
  end.
Definition after_clear := validated ++ [OverflowError; Drop overflow_id None].
Definition large_history n choice :=
  after_clear ++ [Drop temporary (pending (resolved n choice))].

(* The warning belongs to acquisition. On its exceptional branch
   validation has already released the rejected temporary. *)
Definition result n (promote : bool) choice :=
  if promote then Raised warning_id else
  if fits true 64 n then Returned n else resolved n choice.
Definition final_history n (promote : bool) choice :=
  if promote then observed (Some warning_id) else
  if fits true 64 n then observed None else large_history n choice.

Lemma fits_iff n : fits true 64 n = true <-> in_field true 64 n.
Proof. by rewrite /fits /in_field Bool.andb_true_iff !Z.leb_le. Qed.

Lemma read_large n choice :
  ~in_field true 64 n ->
  effect_at (read_index (profile n false) (policy choice) n)
    validated (Returned None) after_clear.
Proof.
  intros Hlarge. apply (matched_at _ _ _ _ overflow_id (validated ++ [OverflowError]));
    first done.
  - by intros e last.
  - done.
  - by intros last.
Qed.

Lemma converted_large n choice :
  ~in_field true 64 n ->
  effect_at (number_size (profile n false) (policy choice) source (argument choice)) []
    (resolved n choice) (large_history n choice).
Proof.
  intros Hlarge. apply (recover_exact _ _ _ _ temporary n _ validated after_clear _
    after_clear _ (validated_index n) (read_large n choice Hlarge)); last by intros last.
  destruct choice; first by intros out final.
  all: intros out final; split;
    [by intros (e & -> & -> & ->)|intros [-> ->]; by eexists; split; first reflexivity].
Qed.

Theorem size_exact n promote choice :
  effect_at (number_size (profile n promote) (policy choice) source (argument choice)) []
    (result n promote choice) (final_history n promote choice).
Proof.
  destruct promote; first by apply index_failure, rejected_index.
  rewrite /result /final_history. destruct (fits true 64 n) eqn:Hfit.
  - apply (small_exact _ _ _ _ temporary n _ validated _ (validated_index n));
      last by intros last. by apply fits_iff.
  - apply converted_large. intros Hn. apply fits_iff in Hn. congruence.
Qed.

(* The old rule can be used on fitting inputs. This model deliberately
   records the provisional report and clear, so compatibility on an
   oversized answer cannot be inferred just from the final integer. *)
Definition original n choice : conversion_model history nat nat := {|
  feature := λ _ _ _, false;
  convert := λ _ _ _ _ _ _, False;
  index_value := invoke_index (indexed_model (profile n false));
  invalid_base := λ _ _ _ _, False;
  format_integer := λ _ _ _ _ _, False;
  unicode_result := λ _ _, False;
  exception_class := allowed;
  overflow_error := λ cls, install choice cls source
|}.

Lemma original_index n choice :
  effect_at (index_value (original n choice) source) [] (Returned n) (observed None).
Proof.
  apply (chain_success_at _ _ _ _ _ _ _ (validated_index n)).
  apply (cleanup_at _ _ _ _ _ validated); by intros.
Qed.

Lemma original_history n choice out after :
  index_size (original n choice) long_max source (argument choice) [] out after ->
  after = observed None.
Proof.
  intros Hstep. inversion Hstep as
    [e last Hget|z last Hget Hfit|z last _ Hget Hbig|z mid cls e last _ Hget Hbig Hraise]; subst;
    apply (original_index n choice) in Hget as [Heq Hnext]; try done.
  by destruct Hraise as [_ ->].
Qed.

Theorem projection_at n choice :
  covers_large (profile n false) (policy choice) (original n choice)
    source (argument choice) [] <-> in_field true 64 n.
Proof.
  split.
  - intros Hcover. destruct (decide (in_field true 64 n)) as [Hfits|Hlarge]; first done.
    exfalso. have Hshare : shared_index (profile n false) (original n choice) source [].
    { by intros out after. }
    have Hnew := converted_large n choice Hlarge.
    have Hold := proj2 (projection_iff _ (policy choice) _ _ _ _ Hshare) Hcover.
    have Hobs := original_history n choice _ _ (Hold _ _ (proj2 (Hnew _ _) (conj eq_refl eq_refl))).
    discriminate.
  - intros Hfit tmp z mid out ready after Hi Hbad _ _.
    apply (validated_index n) in Hi as [[= -> ->] _]. contradiction.
Qed.
