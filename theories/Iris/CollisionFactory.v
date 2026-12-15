From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Number SequenceStorage DictStorage
  SetStorage SetAdd LinearSet SetFactory Collections PopulateSet DictTransfer GraphTransfer
  DictInsertion DictCollision CollisionFactory CollisionTrace.
From SnakeEyes.Iris Require Import Contract Ownership GraphHandles GraphIndicator GraphRoots
  Realization RealizeEffects SetStorage DictionaryState DictRealization SetFactory Effects
  DictTransfer CollisionStorage Reference FactoryMeasure GraphTransfer DictCollision DictInsertion
  Keyed ObjectCall Publication LengthConversion Collections PopulateSet RealizePublication.
Require SnakeEyes.Iris.TupleSet.

Section Build.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_mapG Σ Id (set_entry Id)}.
  Variable γ : object_names.
  Variable η κ ζ : gname.
  Local Notation state := (set_world Id).
  Local Notation hold := (root γ).
  Local Notation drop := (drop_input γ).
  Implicit Types (w : state) (x key : Id) (err : option Id) (frozen : bool).
  Context `{!ghost_varG Σ (option Id)}.
  Variable δ : gname.
  Variable p : collision_profile Id.
  Local Notation src := (origin p).
  Local Notation target := (destination p).
  Local Notation exc := (memory_error p).
  Local Notation classes := (set_types p).
  Local Notation witness := (truth_token p).
  Local Notation family := (factory_runtime γ η κ ζ classes target δ exc).

  Context {maximum : Z}.
  Variable common : hash_value maximum.
  Variable mode : option bool.
  Local Notation test := (DictCollision.probes src mode witness common).
  Local Notation whole := (CollisionStorage.runtime γ η κ ζ δ p).
  Local Notation allowed := (CollisionFactory.allowed p common).

  Variable base : collection_model state Id Id.
  Local Notation m := (CollisionFactory.plan p common mode base).
  Local Notation plan := (DictInsertion.population m).
  Local Notation graph := (CollisionFactory.graph p base).
  Local Notation model := (CollisionFactory.model p common mode base).
  Local Notation assigned := (DictInsertion.prepared m graph).
  Local Notation loan := (graph_handle γ).
  Local Notation denotes := (@eq (option Id)).
  Local Notation allowed_source := (PopulateSet.admitted plan graph).
  Local Notation saved := (CollisionFactory.stored common).
  Local Notation view := (GraphTransfer.view saved).
  Local Notation put := (DictCollision.insert γ η κ ζ δ p mode (maximum := maximum)).
  Local Notation copy := (GraphTransfer.walk γ η κ ζ saved put).
  Local Notation reserve frozen := (make γ η κ ζ classes target δ exc frozen).
  Local Notation free := (SetFactory.fresh target).
  Local Notation reserve_spec := (λ (_ : Id) (_ : option Id) (before after : state), after = before).

  Definition argument (d : Id) : iProp Σ := ⌜d = src⌝%I.
  Definition input := PopulateSet.argument hold argument.

  Lemma projection w err :
    whole w err ⊣⊢ family w err ∗ ⌜free w -> CollisionFactory.ready p w⌝ ∗
      exclusive γ κ src.
  Proof.
    iSplit.
    - iIntros "[[[Hv %Hready]|Hw] $]".
      + iSplit; [by iLeft|done].
      + iDestruct (installed_used with "Hw") as %Hused.
        iSplit; [by iRight|by iPureIntro; intros Hbad; destruct (Hused Hbad)].
    - iIntros "([Hv|Hw] & %Hready & $)"; last by iRight.
      iDestruct (bi.sep_elim_l with "Hv") as %[Hfree _].
      iLeft. iFrame "Hv". by iPureIntro; apply Hready.
  Qed.

  Definition allocation : binding Σ bool (api_result Id Id).
  Proof.
    refine {| run := λ frozen Φ, run (reserve frozen) None (λ v, match v with
    | Some x => Φ (Returned x)
    | None => Φ (Raised exc)
    end) |}.
    iIntros (frozen Φ Ψ) "H Hk". iApply (run_wand (reserve frozen) with "H").
    iIntros ([x|]) "H"; by iApply "Hk".
  Defined.

  Lemma realize_allocation : realizable allocation.
  Proof.
    iIntros (frozen Φ) "H".
    iMod (realize_make γ η κ ζ classes target δ exc frozen None _ with "H")
      as ([x|]) "H"; [by iExists (Returned x)|by iExists (Raised exc)].
  Qed.

  Lemma eligible frozen : ⊢ eligible_spec plan graph whole argument frozen.
  Proof.
    iIntros "!>" (d w ->) "Hw".
    iEval (rewrite projection) in "Hw". iDestruct "Hw" as "(Hw & %Hready & _)".
    iDestruct (TupleSet.availability with "Hw") as %[Hgiven|Hused].
    - iPureIntro. by apply select_ready; apply Hready; exact (proj1 Hgiven).
    - iPureIntro. intros x mid Halloc.
      by apply (exhausted_at classes target exc graph w frozen Hused) in Halloc as [He _].
  Qed.

  Lemma allocation_correct : ⊢ allocation_spec plan whole hold allocation.
  Proof.
    iIntros "!>" (frozen w) "Hw". iEval (rewrite projection) in "Hw".
    iDestruct "Hw" as "(Hw & %Hready & Hd)".
    iDestruct (TupleSet.availability with "Hw") as %Havailable.
    iPoseProof (SetFactory.constructor_correct γ η κ ζ classes target δ exc graph frozen) as "#Hnew".
    iPoseProof ("Hnew" $! None None w with "[] Hw") as "H"; first done.
    iApply (run_wand (reserve frozen) with "H"). iIntros (v) "H".
    iDestruct "H" as (out) "[Href H]". iDestruct "H" as (mid Hrun) "[_ Hw]".
    destruct Havailable as [Hgiven|Hused].
    - apply (create_at _ _ _ _ _ _ Hgiven) in Hrun as [-> ->].
      iDestruct (reference_exact γ (Some target) v with "Href") as "[-> Hx]".
      iExists (SetFactory.allocate classes target w frozen). iFrame "Hx". iSplit.
      + iPureIntro. by apply (create_at classes target exc graph w frozen Hgiven).
      + rewrite projection. iFrame. iPureIntro. intros Hbad.
        by destruct (allocated_used classes target w frozen Hbad).
    - apply (exhausted_at _ _ _ _ _ _ Hused) in Hrun as [-> ->].
      iDestruct "Href" as %Hv. change (v = None) in Hv. subst v.
      iExists w. iSplit; first by iPureIntro; apply (exhausted_at classes target exc graph w frozen Hused).
      rewrite projection. by iFrame.
  Qed.

  Lemma freeing :
    ⊢ release_spec whole denotes loan reserve_spec (graph_drop γ).
  Proof.
    iIntros "!>" (v obj w err) "Href Hw". iEval (rewrite projection) in "Hw".
    iDestruct "Hw" as "(Hw & %Hready & Hd)".
    iPoseProof (factory_release γ η κ ζ classes target δ exc) as "#Hdrop".
    iApply (run_wand (graph_drop γ) with "(Hdrop Href Hw)"). iIntros (_) "H".
    iDestruct "H" as (after Hstep) "Hw".
    have Heq : after = w by destruct obj. subst after. iExists w.
    rewrite projection. by iFrame.
  Qed.

  Lemma drop_correct : ⊢ drop_value_spec whole hold reserve_spec drop.
  Proof.
    iIntros "!>" (x err w) "Hx Hw". iPoseProof freeing as "#Hdrop".
    iApply ("Hdrop" $! (Some x) (Some x) w err with "[Hx] Hw"). by iExists x; iFrame.
  Qed.

  (* The reservation covers both initial keys. The physical suffix
     can be arbitrarily long, but is never inserted in this profile. *)
  Definition preflight : binding Σ (Id * Id) (api_result unit Id) := pure_binding (λ _, tt).

  Lemma preflight_correct :
    ⊢ keyed_spec whole loan loan allowed_source (ensure m) preflight.
  Proof.
    iIntros "!>" (a b x key w _) "Hx Hkey Hw". iExists w. by iFrame.
  Qed.

  Lemma walk_correct :
    ⊢ transfer_spec view (after_hash test backend) whole hold assigned copy.
  Proof.
    iApply (walk_framed γ η κ ζ saved put δ target exc (after_hash test backend)
      assigned whole allowed (safe p common mode base) (CollisionFactory.bounded p common mode base)
      with "[] []").
    - iIntros "!>" (x d pos w Hactive) "Hw".
      have [_ [Hreg _]] := invariant p common mode base _ _ _ Hactive.
      iDestruct (CollisionStorage.expose γ η κ ζ δ p w None Hreg with "Hw") as "[$ Hd]".
      iIntros "Hw". iApply restore. by iFrame.
    - iApply DictCollision.insert_correct.
  Qed.

  Definition track : binding Σ (bool * Id) unit.
  Proof.
    refine {| run := λ _ Φ, Φ tt |}.
    iIntros (a Φ Ψ) "H Hk". by iApply "Hk".
  Defined.

  Lemma track_correct : ⊢ tracking_spec plan graph whole hold track.
  Proof.
    iIntros "!>" (frozen x done Hready) "Hx Hw".
    destruct Hready as (d & before & mid & Haccept & Halloc & Hfill).
    destruct Haccept as [_ [-> Hshape]].
    destruct (filled_at p common mode base frozen before x mid Halloc ltac:(by split))
      as [-> Hrun].
    apply Hrun in Hfill as [_ ->].
    iExists (result p common mode before frozen). iFrame.
    iPureIntro. by apply (seal_at p common mode base).
  Qed.

  Definition published frozen :=
    publish_binding (construct allocation (fill_keys preflight copy) track drop frozen)
      (publish_logical (Σ := Σ)).
  Local Notation constructor frozen := (owned_binding denotes loan (published frozen)).

  Lemma constructor_correct frozen :
    ⊢ set_new_spec model whole input frozen (constructor frozen).
  Proof.
    iApply (implement_dictionary m graph whole hold argument preflight copy allocation track
      drop denotes loan publish_logical frozen with "[] [] [] [] [] [] []").
    - iApply eligible.
    - iApply allocation_correct.
    - iApply preflight_correct.
    - iApply walk_correct.
    - iApply track_correct.
    - iApply drop_correct.
    - iApply logical_publication.
  Qed.

  Lemma realize_published frozen : realizable (published frozen).
  Proof.
    apply realize_publication; last apply realize_logical.
    apply realize_construct.
    - apply realize_allocation.
    - apply realize_fill; first apply realize_pure.
      apply realize_walk. apply DictCollision.realize_insert.
    - iIntros (a Φ) "H". by iExists tt.
    - apply realize_drop_input.
  Qed.
End Build.
