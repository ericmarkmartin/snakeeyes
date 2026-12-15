From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Lookup LookupProgram.
From SnakeEyes.Iris Require Import Contract Effects Ownership Reference ObjectCall
  OperatorPhase Publication Realization GraphTransition LogicalLookup LogicalRun LookupProgram.

Section Run.
  Context `{Countable Id, !objectsG Σ Id} {W : Type} `{!ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable pool : object_heap Id.
  Variable η : gname.
  Variable p : lookup_program W Id Id.
  Hypothesis Hlive : ∀ x, live pool x.
  Local Notation runtime := (state (W:=W) γ pool η).
  Local Notation hold := (root γ).
  Local Notation receive := (logical_handle hold).
  Local Notation denotes := (@eq (option Id)).
  Local Notation names := (λ (_ : W) (_ : Id), True).
  Local Notation entry := (raw_get (read γ pool η p)).
  Local Notation optional_entry := (raw_optional (lookup γ pool η p)).
  Local Notation presence_entry := (presence_call γ pool η p).

  Lemma logical_reference x v :
    optional_owned denotes receive x v -∗ ⌜v = x⌝ ∗ accepted_ref hold x.
  Proof.
    exact (LogicalRun.logical_reference hold x v).
  Qed.

  Variable x k : Id.
  Variable w : W.
  Local Notation get_result := (Runtime.LookupProgram.read p x k w).
  Local Notation item := (optional p x k w).
  Local Notation get_handle := ((encode_result Some None get_result.1).1).
  Local Notation handle := ((encode_result id None item.1).1).

  Lemma run_get :
    hold x -∗ hold k -∗ runtime w None -∗
    run entry (x,k) (λ v, ⌜v = get_handle⌝ ∗ hold x ∗ hold k ∗
      accepted_ref hold get_handle ∗ runtime get_result.2 (pending get_result.1))%I.
  Proof.
    iApply (logical_get_at (model p) runtime hold x k w (read γ pool η p)
      _ _ (read_at p x k w) with "[]").
    iApply (get_call_ok γ pool η p names Hlive).
  Qed.

  Lemma run_optional :
    hold x -∗ hold k -∗ runtime w None -∗
    run optional_entry (x,k) (λ pair, ⌜pair = (optional_status item.1,handle)⌝ ∗
      hold x ∗ hold k ∗ accepted_ref hold handle ∗ runtime item.2 (pending item.1))%I.
  Proof.
    iApply (logical_optional_at (model p) runtime hold x k w (lookup γ pool η p)
      _ _ (optional_at p x k w) with "[]").
    iApply (optional_call_ok γ pool η p names Hlive).
  Qed.

  Lemma run_presence policy :
    let answer := check p policy x k w in
    hold x -∗ hold k -∗ runtime w None -∗
    run (presence_entry policy) (x,k) (λ r,
      ⌜r = answer.1⌝ ∗ hold x ∗ hold k ∗ runtime answer.2 (pending answer.1))%I.
  Proof.
    intros answer.
    iApply (logical_presence_at (model p) runtime hold x k w policy
      (presence_entry policy) _ _ (check_at p policy x k w) with "[]").
    iApply (presence_call_ok γ pool η p names Hlive).
  Qed.

  (* These updates exercise the total logical implementation, including
     publication, without assuming any call contract. *)
  Lemma execute_get :
    hold x -∗ hold k -∗ runtime w None ==∗
    hold x ∗ hold k ∗ accepted_ref hold get_handle ∗ runtime get_result.2 (pending get_result.1).
  Proof.
    iIntros "Hx Hk Hw".
    iPoseProof (run_get with "Hx Hk Hw") as "H".
    iMod (realize_raw_get _ (realize_read γ pool η p) (x,k) _
      with "H") as (v) "[_ H]". by iFrame.
  Qed.

  Lemma execute_optional :
    hold x -∗ hold k -∗ runtime w None ==∗
    hold x ∗ hold k ∗ accepted_ref hold handle ∗ runtime item.2 (pending item.1).
  Proof.
    iIntros "Hx Hk Hw".
    iPoseProof (run_optional with "Hx Hk Hw") as "H".
    iMod (realize_raw_optional _ (realize_lookup γ pool η p) (x,k) _
      with "H") as (pair) "[_ H]". by iFrame.
  Qed.

  Lemma execute_presence policy :
    let answer := check p policy x k w in
    hold x -∗ hold k -∗ runtime w None ==∗
    hold x ∗ hold k ∗ runtime answer.2 (pending answer.1).
  Proof.
    iIntros (answer) "Hx Hk Hw".
    iPoseProof (run_presence policy with "Hx Hk Hw") as "H".
    iMod (realize_presence_call γ pool η p policy (x,k) _
      with "H") as (r) "[_ H]". by iFrame.
  Qed.
End Run.
