From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Number SequenceStorage
  DictStorage SetStorage SetFactory Collections CollisionFactory CollisionTrace
  CollisionCount Length ContainerSize TemporarySize SetCount.
From SnakeEyes.Iris Require Import Contract Ownership GraphHandles GraphIndicator GraphRoots
  SetStorage SetState SetFactory FactoryMeasure ObjectCall CollisionStorage CollisionFactory
  SetCount RealizeOwned Temporary TemporarySize ContainerSize.

Section Run.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_mapG Σ Id (set_entry Id)}.
  Variable γ : object_names.
  Variable η κ ζ : gname.
  Local Notation state := (set_world Id).
  Implicit Types (w : state) (x key : Id) (err : option Id) (frozen : bool).
  Context `{!ghost_varG Σ (option Id)}.
  Variable δ : gname.
  Variable p : collision_profile Id.
  Local Notation src := (origin p).
  Local Notation target := (destination p).
  Local Notation exc := (memory_error p).
  Local Notation classes := (set_types p).

  Context {maximum : Z}.
  Variable common : hash_value maximum.
  Variable mode : option bool.
  Local Notation whole := (CollisionStorage.runtime γ η κ ζ δ p).

  Variable base : collection_model state Id Id.
  Local Notation model := (CollisionFactory.model p common mode base).
  Local Notation loan := (graph_handle γ).
  Local Notation denotes := (@eq (option Id)).
  Local Notation reserve_spec := (λ (_ : Id) (_ : option Id) (before after : state), after = before).

  Local Notation source := (CollisionFactory.input γ p).
  Local Notation input := (source src (Some src)).
  Local Notation make frozen := (published γ η κ ζ δ p common mode frozen).
  Local Notation client frozen := (set_call model frozen).
  Local Notation call frozen := (client frozen (Some src)).
  Local Notation new frozen := (CollisionFactory.constructor_correct γ η κ ζ δ p
    common mode base frozen).
  Local Notation real frozen := (realize_published γ η κ ζ δ p common mode frozen).
  Local Notation last_world w frozen := (result p common mode w frozen).
  Local Notation occupied := (CollisionStorage.active γ η κ ζ δ p).

  Lemma run_new w frozen :
    SetFactory.prepared classes target w -> CollisionFactory.ready p w ->
    input -∗ whole w None ==∗
    ∃ out v, ⌜out = returned p mode⌝ ∗ result_reference denotes loan out v ∗
      input ∗ occupied (last_world w frozen) (pending out).
  Proof.
    iIntros (Hgiven Hready) "Hp Hw".
    iPoseProof (new frozen) as "#Hmake".
    iPoseProof ("Hmake" $! src (Some src) w with "Hp Hw") as "H".
    iMod (run_owned denotes loan _ src _ (real frozen) with "H") as (out v) "[Href H]".
    iDestruct "H" as (after Hstep) "[Hp Hw]".
    apply (construct_at _ _ _ _ _ _ Hgiven Hready) in Hstep as [-> ->].
    iModIntro. iExists (returned p mode),v. iFrame. iSplit; first done.
    by iApply (CollisionStorage.expose _ _ _ _ _ _ _ _
      (CollisionTrace.installed p common mode frozen w)).
  Qed.

  Variable limit : Z.
  Local Notation counts := (sizes limit (Id := Id)).
  Local Notation measure := (size γ η κ ζ limit).
  Local Notation tested := (λ _ : Id, emp%I).
  Local Notation output := (api_result (length_value limit) Id).

  Lemma size_correct :
    ⊢ container_size_spec counts whole loan SetEntries measure.
  Proof.
    iIntros "!>" (q x w n Hsize) "Hx Hw".
    iEval (rewrite projection) in "Hw". iDestruct "Hw" as "(Hw & %Hready & Hd)".
    iPoseProof (factory_size γ η κ ζ classes target δ exc limit) as "#Hsize".
    iApply (run_wand measure with "(Hsize [//] Hx Hw)"). iIntros (value) "(%He & Hx & Hw)".
    rewrite projection. by iFrame.
  Qed.

  Lemma execute frozen w :
    sized counts SetEntries (call frozen) w ->
    input -∗ whole w None ==∗
    ∃ out after, ⌜temporary_size counts SetEntries reserve_spec (call frozen) w out after⌝ ∗
      input ∗ whole after (pending out).
  Proof.
    iIntros (Hvalid) "Hp Hw".
    iMod (perform_measured counts SetEntries whole source loan loan denotes tested reserve_spec
      (client frozen) (make frozen) measure (graph_drop γ) src (Some src) w Hvalid
      (real frozen) (realize_size γ η κ ζ limit) (realize_drop γ)
      with "[] [] [] [] Hp Hw") as (out) "H".
    - iApply (new frozen).
    - iApply size_correct.
    - iApply freeing.
    - iIntros "!>" (h x) "H". iFrame. by auto.
    - iModIntro. by iExists out.
  Qed.

  Lemma run_count w frozen :
    (2 <= limit)%Z -> SetFactory.prepared classes target w -> CollisionFactory.ready p w ->
    input -∗ whole w None ==∗
    ∃ out : output, ⌜(encode_result length_Z (-1)%Z out).1 = CollisionCount.answer mode /\
        pending out = pending (returned p mode)⌝ ∗
      input ∗ occupied (last_world w frozen) (pending out).
  Proof.
    iIntros (Hbound Hgiven Hready) "Hp Hw".
    destruct (measure_at p common mode base limit reserve_spec w frozen (last_world w frozen)
      Hbound Hgiven Hready ltac:(destruct mode; done)) as [Hvalid [out [Hcode [Hpending Hexact]]]].
    iMod (execute frozen w Hvalid with "Hp Hw") as (reply after Hrun) "[Hp Hw]".
    apply Hexact in Hrun as [-> ->].
    iModIntro. iExists out. iFrame. iSplit; first done.
    by iApply (CollisionStorage.expose _ _ _ _ _ _ _ _
      (CollisionTrace.installed p common mode frozen w)).
  Qed.

  Lemma run_retry w frozen :
    input -∗ occupied w None ==∗
    ∃ out : output, ⌜out = Raised exc⌝ ∗ input ∗ occupied w (pending out).
  Proof.
    iIntros "Hp [Hw Hd]". iDestruct (installed_used with "Hw") as %Hused.
    destruct (construction_error counts SetEntries reserve_spec _ _ _ _
      (CollisionCount.occupied p common mode base w frozen Hused)) as [Hvalid Hexact].
    iMod (execute frozen w Hvalid with "Hp [Hw Hd]") as (reply after Hrun) "[Hp Hw]".
    { iApply restore. by iFrame. }
    apply Hexact in Hrun as [-> ->].
    iDestruct "Hw" as "[[[Hv _]|Hw] Hd]".
    - iDestruct (bi.sep_elim_l with "Hv") as %[Hfree _]. by destruct (Hused Hfree).
    - iModIntro. iExists (Raised exc). by iFrame.
  Qed.
End Run.
