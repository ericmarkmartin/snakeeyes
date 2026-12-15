From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Indexed SequenceStorage
  DictWalk DictStorage GraphExtension ContainerAllocation.
From SnakeEyes.Iris Require Import Contract Ownership SequenceStorage DictStorage Realization.

(* The shared object heap and the appropriate payload table grow in one
   update. A new shape permission accompanies each new record. *)
Section Allocation.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id)}.
  Variable γ : object_names.
  Variable η κ : gname.
  Local Notation state := (dictionary_world Id).
  Local Notation store := (dictionary_store γ η κ).
  Local Notation graph w := (sequence_heap (sequence_part w)).
  Implicit Types (a : allocation Id) (plan : list (allocation Id)) (w : state).

  Definition shape a :=
    match body a with
    | Rows xs => dictionary_fact γ κ (address a) 1 (header a) xs
    | Elements family items => published γ η (address a) 1 (header a) family items
    end.
  Definition shapes plan := ([∗ list] a ∈ plan, shape a)%I.

  Lemma allocate_one a w rs :
    ready w a -> store w rs ==∗ store (install w a) rs ∗ shape a.
  Proof.
    iIntros (Hready) "((%Hseq & Hs & Hp) & Hm & %Hdict)".
    have Hfresh := proj1 Hready.
    have [Hfree Habsent] := external_fresh w _ Hseq Hdict Hfresh.
    have [Hseq' Hdict'] := consistency w a Hseq Hdict Hready.
    have Hvalid := valid_descriptor w a Hready. rewrite graph_install in Hvalid.
    iMod (object_allocate γ _ _ _ _ Hfresh Hvalid with "Hs") as "[Hs Hd]".
    iEval (rewrite -graph_install) in "Hs".
    rewrite /dictionary_store /sequence_store /shape. iFrame "Hs". iFrame (Hseq' Hdict').
    iEval (rewrite /descriptor /family /references) in "Hd".
    destruct (body a) as [xs|kind items] eqn:Ha.
    - iMod (ghost_map_insert (address a) (header a,xs) Habsent with "Hm") as "[Hm Hrow]".
      iModIntro. rewrite /dictionary_fact dict_record_edges. iFrame "Hd Hrow".
      rewrite /install Ha /=. by iFrame.
    - iMod (ghost_map_insert (address a) (header a,Published kind items) Hfree
        with "Hp") as "[Hp Hrow]".
      iModIntro. rewrite /published /payload_fact. iFrame "Hd Hrow".
      rewrite /install Ha /=. by iFrame.
  Qed.

  Definition create : binding Σ (allocation Id) unit.
  Proof.
    refine {| run := λ a Φ, (∃ w rs, ⌜ready w a⌝ ∗ store w rs ∗
      (store (install w a) rs -∗ shape a -∗ Φ tt))%I |}.
    iIntros (a Φ Ψ) "H Hk". iDestruct "H" as (w rs Hready) "[Hw H]".
    iExists w,rs. iFrame. iSplit; first done.
    iIntros "Hw Hshape". iApply "Hk". by iApply ("H" with "Hw Hshape").
  Defined.

  Lemma realize_create : realizable create.
  Proof.
    iIntros (a Φ) "H". iDestruct "H" as (w rs Hready) "[Hw H]".
    iMod (allocate_one _ _ _ Hready with "Hw") as "[Hw Hshape]".
    iModIntro. iExists tt. by iApply ("H" with "Hw Hshape").
  Qed.

  Fixpoint steps plan (Φ : unit -> iProp Σ) :=
    match plan with
    | [] => Φ tt
    | a :: rest => run create a (λ _, steps rest Φ)
    end.

  Definition build : binding Σ (list (allocation Id)) unit.
  Proof.
    refine {| run := steps |}.
    intros plan Φ Ψ. induction plan as [|a rest IH]; iIntros "H Hk"; first by iApply "Hk".
    iApply (run_wand create with "H"). iIntros (_) "H". by iApply (IH with "H Hk").
  Defined.

  Lemma realize_build : realizable build.
  Proof.
    intros plan Φ. induction plan as [|a rest IH]; iIntros "H"; first by iExists tt.
    iMod (realize_create a _ with "H") as (_) "H". by iApply IH.
  Qed.

  Lemma run_build plan w next rs (Φ : unit -> iProp Σ) :
    prepare w plan = Some next -> store w rs -∗
    (store next rs -∗ shapes plan -∗ Φ tt) -∗ run build plan Φ.
  Proof.
    revert w. induction plan as [|a rest IH]; intros w Hplan; iIntros "Hw Hk".
    - injection Hplan as ->. iApply ("Hk" with "Hw []"). by rewrite /shapes big_sepL_nil.
    - apply prepare_step in Hplan as [Hready Hplan]. iExists w,rs. iFrame.
      iSplit; first done. iIntros "Hw Ha".
      iApply (IH _ Hplan with "Hw"). iIntros "Hw Hrest". iApply ("Hk" with "Hw").
      rewrite /shapes. by iFrame.
  Qed.
End Allocation.
