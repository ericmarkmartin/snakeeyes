From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity ThreadLocal.
From SnakeEyes.Iris Require Import Contract.

Section Local.
  Context {Σ : gFunctors} {K A V : Type} `{Countable Native}.
  Variable key : K -> Qp -> key_phase -> iProp Σ.
  Variable freed : K -> iProp Σ.
  Variable running : worker_id Native -> iProp Σ.
  Variable cell : K -> nat -> worker_id Native -> A -> iProp Σ.
  Variable empty : A.
  Variable allocated : V -> option K -> iProp Σ.
  Variable success observed : V -> bool -> Prop.
  Variable returned : V -> A -> Prop.
  Implicit Types (k : K) (q : Qp) (st : key_phase) (w : worker_id Native)
    (workers : gset (worker_id Native)) (n : nat) (a old : A) (v : V).

  Definition local_alloc_spec (entry : binding Σ unit V) : iProp Σ :=
    (□ run entry tt (λ v, ∃ out, allocated v out ∗
      match out with None => True | Some k => key k 1 (dormant 0) end))%I.

  Definition local_free_spec (entry : binding Σ (option K) unit) : iProp Σ :=
    (□ ∀ (out : option K) st,
      (match out with None => True | Some k => key k 1 st end) -∗ run entry out
      (λ _, match out with None => True | Some k => freed k end))%I.

  Definition local_is_created_spec (entry : binding Σ K V) : iProp Σ :=
    (□ ∀ k q st, key k q st -∗ run entry k (λ v, ⌜observed v (key_ready st)⌝ ∗ key k q st))%I.

  (* A client may distribute the initial empty cells to any finite set
     of workers. Repeating creation on a live key issues no new cells. *)
  Definition initial_cells k n workers : iProp Σ := ([∗ set] w ∈ workers, cell k n w empty)%I.

  Definition creation_post k st workers v : iProp Σ :=
    (∃ ok, ⌜can_create st ok⌝ ∗ ⌜success v ok⌝ ∗ key k 1 (after_create st ok) ∗
      if new_slots st ok then initial_cells k (key_epoch st) workers else True)%I.

  Definition local_create_spec (entry : binding Σ K V) : iProp Σ :=
    (□ ∀ k st workers, key k 1 st -∗ run entry k (creation_post k st workers))%I.

  Definition local_delete_spec (entry : binding Σ K unit) : iProp Σ :=
    (□ ∀ k st, key k 1 st -∗ run entry k (λ _, key k 1 (after_delete st)))%I.

  Definition access k q n w a : iProp Σ :=
    (running w ∗ key k q (created n) ∗ cell k n w a)%I.

  Definition local_set_spec w (entry : binding Σ (K * A) V) : iProp Σ :=
    (□ ∀ k q n old a, access k q n w old -∗ run entry (k,a)
      (λ v, ∃ ok, ⌜success v ok⌝ ∗ access k q n w (stored_value old a ok)))%I.

  Definition local_get_spec w (entry : binding Σ K V) : iProp Σ :=
    (□ ∀ k q n a, access k q n w a -∗ run entry k
      (λ v, ⌜returned v a⌝ ∗ access k q n w a))%I.

  Lemma create_live entry k n :
    local_create_spec entry -∗ key k 1 (created n) -∗
    run entry k (λ v, ⌜success v true⌝ ∗ key k 1 (created n))%I.
  Proof.
    iIntros "#Hentry Hk".
    iPoseProof ("Hentry" $! k (created n) ∅ with "Hk") as "Hrun".
    iApply (run_wand with "Hrun").
    iIntros (v) "H". iDestruct "H" as (ok Hcan Hv) "[Hk _]".
    destruct (create_again n ok Hcan) as [-> _]. iSplit; done.
  Qed.

  Lemma refresh_calls del create k st workers :
    local_delete_spec del -∗ local_create_spec create -∗ key k 1 st -∗
    run del k (λ _, run create k (creation_post k (after_delete st) workers)).
  Proof.
    iIntros "#Hdel #Hcreate Hk".
    iApply (run_wand with "(Hdel Hk)"). iIntros (_) "Hk". iApply ("Hcreate" with "Hk").
  Qed.

  Lemma put_calls set get w k q n old a :
    local_set_spec w set -∗ local_get_spec w get -∗ access k q n w old -∗
    run set (k,a) (λ v, ∃ ok, ⌜success v ok⌝ ∗
      if ok then run get k (λ z, ⌜returned z a⌝ ∗ access k q n w a)
      else access k q n w old)%I.
  Proof.
    iIntros "#Hset #Hget H".
    iApply (run_wand with "(Hset H)"). iIntros (v) "H".
    iDestruct "H" as (ok Hv) "H". iExists ok. iSplit; first done.
    destruct ok; last done. iApply ("Hget" with "H").
  Qed.
End Local.
