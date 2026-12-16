From Stdlib Require Import ZArith List.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Length Indexed
  SequenceStorage GraphTuple GraphCollection GraphCollectionAPI GraphIndex.
From SnakeEyes.Iris Require Import Contract Effects Ownership Publication Reference
  Realization GraphIndex GraphList.

(* The C client keeps its receiver across an effectful call and borrows
   an item of a known family on success. The first result is retained
   in this logical trace so callers can distinguish the two errors. *)
Section Borrow.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_varG Σ (option Id), !ghost_varG Σ (queue_state Id)}.
  Context {A : Type}.
  Variable cfg : collection_config Id.
  Variable reserve : index_reserve cfg.
  Variable γ : object_names.
  Variable η δ ζ : gname.
  Local Notation state := (queue_state Id).
  Local Notation active := (GraphList.runtime cfg γ η δ ζ).
  Local Notation table := (storage cfg).
  Local Notation hold := (root γ).
  Local Notation loan := (logical_handle hold).
  Local Notation answer := (tuple_answer (index_id reserve)).
  Local Notation valid := (λ w : state, live (heap w)).
  Local Notation borrowed := (current_borrow (@eq (option Id)) valid (λ _ : state, @id Id)).
  Variable kind : array_kind.
  Variable i : Z.
  Local Notation get := (GraphIndex.borrow cfg reserve γ η δ ζ kind).
  Variable first : binding Σ Id (api_result A Id).
  Variable action : Id -> effect state A Id.
  Local Notation trace := (api_result A Id * option Id)%type.

  Definition then_borrow : binding Σ Id trace.
  Proof.
    refine {| run := λ x Φ, run first x (λ out,
      match out with
      | Returned _ => run get (x,i) (λ v, Φ (out,v))
      | Raised _ => Φ (out,None)
      end) |}.
    iIntros (x Φ Ψ) "H Hk". iApply (run_wand first with "H"). iIntros ([a|e]) "H".
    - iApply (run_wand get with "H"). iIntros (v) "H". by iApply "Hk".
    - by iApply "Hk".
  Defined.

  Lemma realize_then : realizable first -> realizable then_borrow.
  Proof.
    iIntros (Hreal x Φ) "H". iMod (Hreal x _ with "H") as ([a|e]) "H".
    - iMod (realize_borrow cfg reserve γ η δ ζ kind (x,i) _ with "H") as (v) "H".
      by iExists (Returned a,v).
    - by iExists (Raised e,None).
  Qed.

  Definition ready x w :=
    forall a mid, action x w (Returned a) mid -> is_Some (contents table kind mid x).

  Definition post x w (r : trace) : iProp Σ :=
    (∃ mid, ⌜action x w r.1 mid⌝ ∗ hold x ∗
      match r.1 with
      | Returned _ => ∃ xs, ⌜contents table kind mid x = Some xs⌝ ∗
          ⌜borrowed mid (at_index xs i) r.2⌝ ∗ active mid (pending (answer (at_index xs i)))
      | Raised e => ⌜r.2 = None⌝ ∗ active mid (Some e)
      end)%I.

  Lemma contract x w :
    ready x w -> unary_spec active loan action first -∗
    hold x -∗ active w None -∗ run then_borrow x (post x w).
  Proof.
    iIntros (Hready) "#Hfirst Hx Hw".
    iPoseProof ("Hfirst" $! x x w with "[Hx] Hw") as "H"; first by iFrame.
    iApply (run_wand first with "H"). iIntros (out) "H".
    iDestruct "H" as (mid Hstep) "[[_ Hx] Hw]". destruct out as [a|e].
    - destruct (Hready _ _ Hstep) as [xs Hxs]. iDestruct "Hw" as (rs) "[Hw Hr]".
      iPoseProof (run_borrow cfg reserve γ η δ ζ kind mid rs x xs i Hxs with "Hw") as "H".
      iApply (run_wand get with "H"). iIntros (v) "[%Hv Hw]".
      iExists mid. iFrame "Hx". iSplit; first done. iExists xs.
      iSplit; first done. iSplit; first done. iExists rs. iFrame.
    - iExists mid. by iFrame.
  Qed.

  Lemma success x w a mid xs :
    realizable first -> effect_at (action x) w (Returned a) mid ->
    contents table kind mid x = Some xs ->
    unary_spec active loan action first -∗ hold x -∗ active w None ==∗
    ∃ v, ⌜borrowed mid (at_index xs i) v⌝ ∗ hold x ∗ active mid (pending (answer (at_index xs i))).
  Proof.
    iIntros (Hreal Hstep Hrow) "Hfirst Hx Hw".
    have Hready : ready x w.
    { intros b last Hrun. apply Hstep in Hrun as [_ ->]. by exists xs. }
    iPoseProof (contract x w Hready with "Hfirst Hx Hw") as "H".
    iMod (realize_then Hreal x _ with "H") as ([out v]) "H".
    iDestruct "H" as (last Hrun) "[$ H]".
    destruct (proj1 (Hstep out last) Hrun) as [-> ->].
    iDestruct "H" as (ys Hy) "[%Hv Hw]". rewrite Hrow in Hy. injection Hy as <-.
    iModIntro. iExists v. by iFrame.
  Qed.
  Lemma stopped x w e mid :
    realizable first -> effect_at (action x) w (Raised e) mid ->
    unary_spec active loan action first -∗ hold x -∗ active w None ==∗
    hold x ∗ active mid (Some e).
  Proof.
    iIntros (Hreal Hstep) "Hfirst Hx Hw".
    have Hready : ready x w.
    { intros b last Hrun. apply Hstep in Hrun as [He _]. discriminate. }
    iPoseProof (contract x w Hready with "Hfirst Hx Hw") as "H".
    iMod (realize_then Hreal x _ with "H") as ([out v]) "H".
    iDestruct "H" as (last Hrun) "[$ H]".
    destruct (proj1 (Hstep out last) Hrun) as [-> ->].
    by iDestruct "H" as "[_ $]".
  Qed.
End Borrow.
