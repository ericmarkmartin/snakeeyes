From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity Threads ThreadAPI StateLifecycle Subinterpreters.
From SnakeEyes.Iris Require Import Contract ThreadAPI.

Section Visit.
  Context {Σ : gFunctors} {W I O C E V : Type} `{Countable Native, Countable T, Countable D}.
  Variable model : thread_model W Native T I D.
  Variable worker : worker_id Native.
  Variable ops : lifecycle W T I O C E.
  Variable sub : subinterpreter_model W T I.
  Variable runtime : W -> iProp Σ.
  Variable saved : T -> I -> iProp Σ.
  Variable child_claim : I -> iProp Σ.
  Variable retired : T -> I -> iProp Σ.
  Variable thread_value : option T -> V -> Prop.
  Implicit Types (t u : T) (i j : I) (w : W).

  (* The saved registration is separate from the child's right to
     shut down. The main state can be restored only after detachment. *)
  Definition new_spec (entry : binding Σ unit V) : iProp Σ :=
    (□ ∀ t i w, ⌜can_create_child model worker ops sub t i w⌝ -∗ runtime w -∗
      run entry tt (λ v, ∃ u j entered,
        ⌜thread_value (Some u) v⌝ ∗ ⌜create_child model worker ops sub t i w u j entered⌝ ∗
        saved t i ∗ child_claim j ∗ runtime entered))%I.

  Definition end_spec (entry : binding Σ T unit) : iProp Σ :=
    (□ ∀ u j w, ⌜can_end_child model worker ops sub u j w⌝ -∗ child_claim j -∗ runtime w -∗
      run entry u (λ _, ∃ after, ⌜end_child model worker ops sub u j w after⌝ ∗
        retired u j ∗ runtime after))%I.

  Definition visit_post t i w : iProp Σ :=
    (∃ u j after, ⌜visit_child model worker ops sub t i w u j after⌝ ∗
      retired u j ∗ runtime after)%I.

  Lemma visit_current t i w :
    visit_post t i w -∗ ∃ u j after,
      ⌜attached_thread model worker t i after ∧ t <> u ∧ i <> j⌝ ∗ retired u j ∗ runtime after.
  Proof.
    iIntros "H". iDestruct "H" as (u j after Hsteps) "[Hret Hw]".
    iExists u, j, after. iFrame. iPureIntro.
    have Hvisit : visit model worker ops sub t i w after by exists u, j.
    split; first exact (proj1 (parent_restored _ _ _ _ _ _ _ _ Hvisit)).
    destruct Hsteps as (entered & detached & Hcreate & _).
    by destruct (child_distinct _ _ _ _ _ _ _ _ _ _ Hcreate) as (Ht & Hi & _).
  Qed.

  Lemma visit_calls get create finish restore t i w :
    can_visit model worker ops sub t i w ->
    current_spec model worker runtime (λ t _, thread_value (Some t)) get -∗
    new_spec create -∗ end_spec finish -∗ attach_spec model worker runtime saved restore -∗
    runtime w -∗
    run get tt (λ p, ⌜thread_value (Some t) p⌝ ∗
      run create tt (λ c, ∃ u, ⌜thread_value (Some u) c⌝ ∗
        run finish u (λ _, run restore t (λ _, run get tt (λ v,
          ⌜thread_value (Some t) v⌝ ∗ visit_post t i w)))))%I.
  Proof.
    iIntros (Hsafe) "#Hget #Hnew #Hend #Hrestore Hw".
    have Hstart := proj1 Hsafe. have Hactive := proj1 (proj1 (proj1 Hstart)).
    iApply (run_wand with "(Hget [//] Hw)"). iIntros (p) "[$ Hw]".
    iApply (run_wand with "(Hnew [//] Hw)"). iIntros (c) "H".
    iDestruct "H" as (u j entered Hv Hcreate) "(Ht & Hchild & Hw)".
    iExists u. iSplit; first done.
    have Hcan := visit_can_end _ _ _ _ _ _ _ _ _ _ Hsafe Hcreate.
    iApply (run_wand with "(Hend [//] Hchild Hw)"). iIntros (?) "H".
    iDestruct "H" as (detached Hend) "[Hgone Hw]".
    have Hsaved := parent_saved _ _ _ _ _ _ _ _ _ _ _ Hsafe Hcreate Hend.
    iApply (run_wand with "(Hrestore [//] Ht Hw)"). iIntros (?) "H".
    iDestruct "H" as (after Hattach) "Hw". have Hcurrent := proj1 (proj2 Hattach).
    iApply (run_wand with "(Hget [//] Hw)"). iIntros (v) "[$ Hw]".
    iExists u, j, after. iFrame. iPureIntro. by exists entered, detached.
  Qed.
End Visit.
