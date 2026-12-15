From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity ThreadLocal LegacyTLS.
From SnakeEyes.Iris Require Import Contract ThreadLocal.

Section Legacy.
  Context {Σ : gFunctors} {K A V : Type} `{Countable Native}.
  Variable platform : legacy_platform.
  Variable policy : clear_policy.
  Variable key : K -> Qp -> key_phase -> iProp Σ.
  Variable freed : K -> iProp Σ.
  Variable running : worker_id Native -> iProp Σ.
  Variable cell : K -> nat -> worker_id Native -> A -> iProp Σ.
  Variable empty : A.
  Variable assigned : V -> option K -> Prop.
  Variable returned : V -> A -> Prop.

  Definition legacy_create_spec (entry : binding Σ unit V) : iProp Σ :=
    (□ ∀ workers, run entry tt (λ v, ∃ out, ⌜key_result platform out⌝ ∗ ⌜assigned v out⌝ ∗
       match out with
       | Some k => key k 1 (created 0) ∗ initial_cells cell empty k 0 workers
       | None => True
       end))%I.

  Definition legacy_delete_spec (entry : binding Σ K unit) : iProp Σ :=
    (□ ∀ k, key k 1 (created 0) -∗ run entry k (λ _, freed k))%I.

  (* The legacy operation ignores the native setter's return code.
     Stronger conclusions require a working clear operation. *)
  Definition legacy_clear_spec w (entry : binding Σ K unit) : iProp Σ :=
    (□ ∀ k q old, access key running cell k q 0 w old -∗ run entry k (λ _,
      ∃ next, ⌜cleared_value policy empty old next⌝ ∗ access key running cell k q 0 w next))%I.

  Definition reinit_spec (entry : binding Σ unit unit) : iProp Σ :=
    (□ run entry tt (λ _, True))%I.

  Lemma reinit_frame entry (P : iProp Σ) :
    reinit_spec entry -∗ P -∗ run entry tt (λ _, P).
  Proof.
    iIntros "#H HP". iApply (run_wand with "H"). iIntros (_) "_". done.
  Qed.

  Lemma legacy_probe_calls create del :
    legacy_create_spec create -∗ legacy_delete_spec del -∗
    run create tt (λ v, ∃ out, ⌜key_result platform out⌝ ∗ ⌜assigned v out⌝ ∗
      match out with None => True | Some k => run del k (λ _, freed k) end)%I.
  Proof.
    iIntros "#Hcreate #Hdel". iPoseProof ("Hcreate" $! ∅) as "Hall".
    iApply (run_wand with "Hall"). iIntros (v) "H".
    iDestruct "H" as (out Hcan Hv) "H". iExists out.
    iSplit; first done. iSplit; first done. destruct out as [k|]; last done.
    iDestruct "H" as "[H _]". iApply ("Hdel" with "H").
  Qed.

  Lemma clear_get_calls clear get w k q old :
    legacy_clear_spec w clear -∗ local_get_spec key running cell returned w get -∗
    access key running cell k q 0 w old -∗
    run clear k (λ _, run get k (λ v, ∃ next, ⌜cleared_value policy empty old next⌝ ∗
      ⌜returned v next⌝ ∗ access key running cell k q 0 w next))%I.
  Proof.
    iIntros "#Hclear #Hget H". iApply (run_wand with "(Hclear H)"). iIntros (_) "H".
    iDestruct "H" as (next Hnext) "H".
    iApply (run_wand with "(Hget H)"). iIntros (v) "H".
    iExists next. iSplit; done.
  Qed.
End Legacy.
