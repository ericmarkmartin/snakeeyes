From Stdlib Require Import List ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Indexed Slices SequenceStorage
  GraphCollection GraphSplice GraphList SplicePreparation.
From SnakeEyes.Iris Require Import Contract Ownership OperatorPhase Realization StorageRead
  GraphIndicator GraphCollection GraphList.

Section Preparation.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_varG Σ (option Id), !ghost_varG Σ (queue_state Id)}.
  Variable cfg : collection_config Id.
  Variable space : splice_capacity cfg.
  Variable γ : object_names.
  Variable η δ ζ : gname.
  Local Notation state := (queue_state Id).
  Local Notation store := (managed cfg γ η δ ζ).
  Local Notation hold := (root γ).
  Local Notation optional := (accepted_ref hold).
  Local Notation entries := (api_result (list Id) Id).
  Local Notation source := (binding Σ (Id * Id) entries).
  Local Notation operation := (binding Σ (Id * option Id) entries).
  Implicit Types (w : state) (rs : gmultiset Id) (x y : Id) (h : sequence_header Id)
    (input : option Id) (xs : list Id) (out : entries).

  Definition read := storage_read (λ w rs, store w rs None) (choose cfg space).

  (* Only a failed copy installs an exception here. A conversion by
     the fallback is responsible for its own exception indicator. *)
  Definition convert (iter : source) : operation.
  Proof.
    refine {| run := λ a Φ, run read a (λ selected,
      match selected with
      | Some (Returned ys) => Φ (Returned ys)
      | Some (Raised e) => run (graph_raise γ δ) (Some e) (λ _, Φ (Raised e))
      | None => match a.2 with
                | Some y => run iter (a.1,y) Φ
                | None => False%I
                end
      end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand read with "H").
    iIntros ([[ys|e]|]) "H".
    - by iApply "Hk".
    - iApply (run_wand (graph_raise γ δ) with "H"). iIntros (_) "H". by iApply "Hk".
    - destruct a as [x [y|]]; last done. by iApply (run_wand iter with "H Hk").
  Defined.

  Lemma realize_convert iter : realizable iter -> realizable (convert iter).
  Proof.
    iIntros (Hiter [x input] Φ) "H".
    iMod (realize_storage_read _ _ _ _ with "H") as ([[ys|e]|]) "H".
    - by iExists (Returned ys).
    - iMod (realize_raise γ δ _ _ with "H") as (_) "H". by iExists (Raised e).
    - destruct input as [y|]; last done. by iApply (Hiter (x,y)).
  Qed.

  Variable base : slice_model state Id Id.
  Local Notation m := (GraphSplice.model cfg space base).
  Variable domain : Id -> option Id -> Prop.

  (* Inputs are lent through the conversion. Unknown iterables can
     mutate the list. A successful conversion identifies a current row
     and supplies live replacement items in that new world. *)
  Definition iter_spec (iter : source) : iProp Σ :=
    (□ ∀ w rs x h xs y,
      ⌜domain x (Some y)⌝ -∗ ⌜row w x h xs⌝ -∗
      ⌜x ≠ y⌝ -∗ ⌜exact_input cfg w y = None⌝ -∗
      hold x -∗ hold y -∗ store w rs None -∗
      run iter (x,y) (λ out, ∃ after,
        ⌜prepare base x y w out after /\ ready x out after⌝ ∗
        hold x ∗ hold y ∗ store after rs (pending out)))%I.

  Definition spec (entry : operation) : iProp Σ :=
    (□ ∀ w rs x h xs input, ⌜domain x input⌝ -∗ ⌜row w x h xs⌝ -∗
      hold x -∗ optional input -∗ store w rs None -∗
      run entry (x,input) (λ out, ∃ after,
        ⌜prepare_items m x input w out after /\ ready x out after⌝ ∗
        hold x ∗ optional input ∗ store after rs (pending out)))%I.

  Lemma implementation iter : iter_spec iter -∗ spec (convert iter).
  Proof.
    iIntros "#Hiter !>" (w rs x h xs input Hallow Hrow) "Hx Hy Hw".
    iApply (run_storage_read (λ w rs, store w rs None) (choose cfg space) w rs
      _ _ _ (choose_row cfg space w x h xs input Hrow) with "Hw"). iIntros "Hw".
    destruct (fast cfg space w x xs input) as [out|] eqn:Hroute.
    - iDestruct (GraphList.sound cfg γ η δ ζ _ _ _ with "Hw") as %(Hsafe & Hok & Hclosed).
      destruct (fast_sound cfg space base _ _ _ _ _ _ Hrow Hok Hclosed Hroute)
        as (Hprepare & Hready & Herror).
      destruct out as [ys|e].
      + iExists w. by iFrame.
      + have He : e = memory cfg by apply Herror. subst e.
        iDestruct "Hw" as "[Hw Hd]".
        iPoseProof (install_error cfg γ η δ ζ rs w _ (memory_live cfg w Hsafe) with "Hw")
          as "H".
        iApply (run_wand (graph_raise γ δ) with "H"). iIntros (_) "Hw".
        iExists w. by iFrame.
    - apply slow in Hroute as (y & -> & Hne & Hopaque).
      iPoseProof ("Hiter" $! w rs x h xs y with "[//] [//] [//] [//] Hx Hy Hw") as "H".
      iApply (run_wand iter with "H"). iIntros (out) "H".
      iDestruct "H" as (after [Hprep Hready]) "(Hx & Hy & Hw)".
      iExists after. iFrame. iPureIntro. split; last done.
      by apply (fallback cfg space base _ _ _ _ _ Hne Hopaque).
  Qed.

  (* A delete or self assignment has no iterable callback premise. *)
  Lemma direct_only iter :
    (forall x y, domain x (Some y) -> x = y) -> ⊢ spec (convert iter).
  Proof.
    intros Hself. iApply implementation.
    iIntros "!>" (w rs x h xs y Hallow _ Hne). by destruct (Hne (Hself x y Hallow)).
  Qed.
End Preparation.
