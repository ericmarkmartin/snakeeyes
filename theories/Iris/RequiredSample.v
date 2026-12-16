From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Tracing ParseArgs ArgumentSlots
  GraphArguments ArgumentExample RequiredObject RequiredSample.
From SnakeEyes.Iris Require Import Contract Ownership Methods GraphHandles Collection
  GraphBootstrap CountedGraph CountedSweep CursorState ArgumentSlots GraphArguments RequiredHandle.

Section Sample.
  Context `{!objectsG Σ nat, !ghost_varG Σ (option nat)}.
  Local Notation state := (λ γ ρ, counted γ ρ system typ).
  Local Notation earned := (with_return Some reserved).
  Local Notation picked := RequiredSample.answer.

  Definition fixture_state γ ρ k :=
    (state γ ρ (input k) initial_roots None ∗ root γ target ∗
     group_facts γ (records (input k)))%I.

  Lemma start_fixture k : ⊢ |==> ∃ γ ρ, fixture_state γ ρ k.
  Proof.
    iMod (bootstrap_graph _ _ (initialized k) (reachable k)) as (γ) "([Hs Hfacts] & _ & Hroots)".
    iEval (rewrite /initial_roots /reserved !big_sepMS_disj_union !big_sepMS_singleton) in "Hroots".
    iDestruct "Hroots" as "[[Hsys Htyp] Ht]".
    iMod (ghost_var_alloc (None : option nat)) as (ρ) "Hslot".
    iModIntro. iExists γ,ρ. by iFrame.
  Qed.

  Lemma counted_roots k both :
    let out := picked k both in with_indicator (earned out) (pending out) = roots k both.
  Proof. rewrite /roots. by destruct (picked k both). Qed.

  Definition saved_graph γ ρ k both :=
    let result := picked k both in
    (state γ ρ (survivors k both) (earned result) (pending result) ∗
     group_facts γ (records (survivors k both)))%I.

  Definition lifetime γ k both :=
    let h := survivors k both in
    (retired γ target ∗
     (match picked k both with
      | Returned x => ⌜x = value ∧ live h value⌝
      | Raised _ => retired γ value
      end) ∗
     match k with
     | Original _ => emp
     | Distinct true => ⌜holds_peer h⌝
     | Distinct false => retired γ second
     end)%I.

  Lemma lifetime_exact γ k both :
    retired_facts γ (losses k both) -∗ lifetime γ k both.
  Proof.
    iIntros "#Hdead". destruct (owner_lost k both) as [d Hd].
    iSplit; first by iApply (retired_member _ _ _ _ Hd with "Hdead").
    iSplit.
    - destruct (picked k both) as [x|e] eqn:Hresult.
      + iPureIntro. exact (on_success k both x Hresult).
      + by iApply (retired_member _ _ _ _ (on_error k both e Hresult) with "Hdead").
    - destruct k as [s|[|]]; first done.
      + iPureIntro. apply distinct_linked.
      + by iApply (retired_member _ _ _ _ (distinct_unlinked both) with "Hdead").
  Qed.

  (* Transitive reachability through the promoted first item lasts
     exactly until the caller drops that final root in this fixture. *)
  Theorem drop_result γ ρ both :
    let h := survivors (Distinct true) both in
    saved_graph γ ρ (Distinct true) both -∗ root γ value ==∗
    state γ ρ (sweep h reserved) reserved None ∗ group_facts γ (records (sweep h reserved)) ∗
    retired γ value ∗ retired γ second.
  Proof.
    iIntros (h) "[Hw Hfacts] Hx".
    iPoseProof (counted_drop γ ρ id (reserve γ system typ) h reserved None value
      (λ _, state γ ρ h reserved None) with "Hx Hw []") as "H"; first by iIntros "$".
    iMod (realize_drop γ (Some value) _ with "H") as (_) "Hw".
    iMod (counted_sweep γ ρ (reserve γ system typ h) h reserved None
      with "[$Hw $Hfacts]") as "([Hw Hfacts] & #Hdead)".
    destruct (last_owner both) as [Hfirst Hsecond].
    iModIntro. iFrame "Hw Hfacts". iSplit.
    - by iApply (retired_member _ _ _ _ Hfirst with "Hdead").
    - by iApply (retired_member _ _ _ _ Hsecond with "Hdead").
  Qed.

  Context `{!ghost_varG Σ (cursor_cell nat)}.

  (* Realize the whole sequence without an ABI, including the
     caller-owned cells and the final graph sweep. *)
  Theorem execute_first k both (a b : option nat) :
    let p := pattern_for both in
    let report := observed k both in
    let out := picked k both in
    ⊢ |==> ∃ γ ρ d e,
      cells handle [d;e] (patch Some [a;b] (writes report)) ∗
      success_refs (root γ) out ∗ saved_graph γ ρ k both ∗ lifetime γ k both.
  Proof.
    iIntros (p report out).
    iMod (start_fixture k) as (γ ρ) "(Hw & Ht & Hfacts)".
    iMod (new_cell (inr a)) as (d) "Hd". iMod (new_cell (inr b)) as (e) "He".
    have Hvalid := pattern_valid target both (format p) (or_introl eq_refl).
    iPoseProof (run_first γ ρ system typ p (input k) reserved target (format p) d [e] a [b]
      Hvalid (pattern_minimum both) (eq_sym (pattern_size both)) with "Ht [Hd He] Hw") as "H";
      first by iFrame.
    iMod (realize_first γ ρ system typ (target,format p,d,[e]) _ with "H")
      as (y) "(_ & Hwords & Hx & Hw)".
    unfold p. rewrite report_exact selection_exact.
    iMod (counted_sweep γ ρ (reserve γ system typ (input k)) (input k) (earned out) (pending out)
      with "[$Hw $Hfacts]") as "([Hw Hfacts] & Hdead)".
    unfold out. rewrite counted_roots.
    iModIntro. iExists γ,ρ,d,e. iFrame "Hwords Hx Hw Hfacts".
    by iApply (lifetime_exact with "Hdead").
  Qed.
End Sample.
