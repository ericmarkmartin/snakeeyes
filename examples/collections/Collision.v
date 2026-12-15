From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Number Length ContainerSize Collections SetStorage SetFactory
  SetCount DictCollision CollisionFactory CollisionTrace CollisionCount.
From SnakeEyes.Iris Require Import Temporary.
From SnakeEyes.CAPI Require Import Unary Binary Stack Reference Size ContainerSize Collections
  TemporaryInt TemporarySize TemporaryKey.
From SnakeEyes.Examples.Collections Require Import Code Proof Dictionary SetMembership.

Section Collision.
  Context `{!refinedcG Σ, Countable Id} {maximum : Z}.
  Variable p : collision_profile Id.
  Variable common : hash_value maximum.
  Local Notation state := (set_world Id).
  Variable base : collection_model state Id Id.
  Variable runtime : state -> option Id -> iProp Σ.
  Variable source owned : loc -> Id -> iProp Σ.
  Local Notation src := (origin p).
  Local Notation target := (destination p).
  Local Notation free := (prepared (set_types p) target).
  Local Notation input q := (live_argument source q (Some src)).
  Local Notation model mode := (CollisionFactory.model p common mode base).
  Local Notation output mode w frozen := (result p common mode w frozen).

  Lemma wp_collision mode (frozen : bool) client make q w :
    free w -> ready p w ->
    fntbl_entry client ((if frozen then impl_client_frozen_new else impl_client_set_new) make) -∗
    set_new_spec (model mode) runtime source owned frozen make -∗ input q -∗ runtime w None -∗
    WP call_ptr client q {{ v, input q ∗
      new_ref_result runtime owned (returned p mode) (output mode w frozen) v }}.
  Proof.
    intros Hfree Hready.
    exact (wp_constructed (model mode) runtime source owned frozen client make q src w
      _ _ (construct_at p common mode base frozen w Hfree Hready)).
  Qed.

  (* The comparison raises the very key it just removed from the
     dictionary. The query and release arguments are unreachable. *)
  Lemma wp_raised_measure frozen client make read drop q w :
    free w -> ready p w ->
    fntbl_entry client (set_size_client frozen make read drop) -∗
    set_new_spec (model None) runtime source owned frozen make -∗ input q -∗ runtime w None -∗
    WP call_ptr client q {{ v, ⌜val_to_Z v ssize_t = Some (-1)⌝ ∗
      input q ∗ runtime (output None w frozen) (Some (candidate p)) }}.
  Proof.
    intros Hfree Hready.
    exact (wp_skip_measure (model None) runtime source owned frozen client make read drop q
      src w (candidate p) _ (construct_at p common None base frozen w Hfree Hready)).
  Qed.

  Lemma wp_raised_contains frozen client make check drop q probe w :
    free w -> ready p w ->
    fntbl_entry client (set_contains_client frozen make check drop) -∗
    set_new_spec (model None) runtime source owned frozen make -∗ input q -∗ runtime w None -∗
    WP call_pair client q probe {{ v, ⌜val_to_Z v i32 = Some (-1)⌝ ∗
      input q ∗ runtime (output None w frozen) (Some (candidate p)) }}.
  Proof.
    intros Hfree Hready.
    exact (wp_skip_lookup (model None) runtime source owned frozen client make check drop q
      probe (Some src) w (candidate p) _ (construct_at p common None base frozen w Hfree Hready)).
  Qed.

  Variable receiver : loc -> Id -> iProp Σ.
  Variable release : Id -> option Id -> state -> state -> Prop.
  Local Notation view := (sizes (max_int ssize_t) (Id := Id)).

  Lemma wp_count collision frozen client make read drop q w after :
    free w -> ready p w ->
    (forall last, release target None (output (Some collision) w frozen) last <-> last = after) ->
    fntbl_entry client (set_size_client frozen make read drop) -∗
    set_new_spec (model (Some collision)) runtime source owned frozen make -∗
    container_size_spec view runtime receiver SetEntries read -∗
    decref_spec runtime owned release drop -∗ object_loan receiver owned wp_if_precond -∗
    input q -∗ runtime w None -∗
    WP call_ptr client q {{ v,
      ⌜val_to_Z v ssize_t = Some (if collision then 1 else 2)⌝ ∗ input q ∗ runtime after None }}.
  Proof.
    iIntros (Hfree Hready Hrelease) "Hfn Hmake Hread Hdrop Hloan Hp Hw".
    destruct (measure_at p common (Some collision) base (max_int ssize_t) release w frozen after
      ltac:(done) Hfree Hready Hrelease) as [Hvalid [out [Hcode [Hpending Hexact]]]].
    iPoseProof (wp_set_new_size_client (model (Some collision)) runtime source owned receiver
      view release frozen client make read drop q (Some src) w Hvalid
      with "Hfn Hmake Hread Hdrop Hloan Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (reply Hv) "H". iDestruct "H" as (last Hstep) "[$ Hw]".
    apply Hexact in Hstep as [-> ->]. iEval (rewrite /Contract.pending_error Hpending) in "Hw". iFrame. iPureIntro.
    by rewrite Hv Hcode; destruct collision.
  Qed.
End Collision.
