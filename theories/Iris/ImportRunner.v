From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects ImportLevel
  CacheProgram ImportSurface ImportRunner.
From SnakeEyes.Iris Require Import Contract Methods Ownership CountedTransition Realization
  PrivateReply Publication Loan ObjectCall RegisteredResult ImportLevel ImportResult ImportLedger.

Section Implementation.
  Context {S : Type} `{Countable Id}.
  Variable c : callbacks S Id.
  Local Notation m := (public c).

  Lemma result_ok key s :
    plain_name m key s ->
    effect_at (direct_result m key) s (run_import c key s).1 (run_import c key s).2.
  Proof.
    intros Hplain out next. rewrite (result_step _ _ _ _ _ Hplain). apply import_ok.
  Qed.

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable pool : object_heap Id.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation hold := (root γ).
  Local Notation state := (counted γ pool η).
  Local Notation result := (returned γ pool η).
  Local Notation closed := (close (cache_ops c)).

  Local Notation public_state := (private_roots γ pool η).
  Local Notation body := (entry c pool γ η).

  Theorem publish {Handle V K : Type} receive (resolve : binding Σ Handle Id)
      (denotes : V -> option K -> Prop) owns (give : binding Σ (api_result Id Id) V) :
    supported c pool ->
    loan_spec public_state receive hold resolve -∗
    publication_spec public_state hold denotes owns give -∗
    direct_spec m public_state receive
      (owned_binding denotes owns (loan_binding resolve (publish_binding body give))).
  Proof.
    iIntros (Hok) "Hresolve Hgive". iApply restrict_direct.
    iApply (publish_loan public_state receive hold hold resolve denotes owns give
      _ body with "Hresolve Hgive []").
    iApply (hidden_ok c pool γ η Hok).
  Qed.

  Corollary logical_entry : supported c pool ->
    ⊢ direct_spec m public_state (logical_handle hold)
       (owned_binding (@eq (option Id)) (logical_handle hold)
         (loan_binding identity_binding (publish_binding body publish_logical))).
  Proof.
    intros Hok. iApply (publish _ _ _ _ _ Hok).
    - iApply logical_loan.
    - iApply logical_publication.
  Qed.

  (* This binding is the prevalidated body of the operation. Validation
     is required when identifying it with the public object API above. *)
  Theorem execute key s rs out next :
    supported c pool -> run_import c key s = (out,next) ->
    hold key -∗ state s rs None ==∗ hold key ∗ result rs out next.
  Proof.
    iIntros (Hok Hnext) "Hkey Hw".
    iPoseProof (run_direct c pool γ η key s rs Hok with "Hkey Hw") as "H".
    iMod (realize c pool γ η key _ with "H") as (r) "H".
    iDestruct "H" as (last Hstep) "H".
    apply (import_ok c key s) in Hstep. rewrite Hnext in Hstep.
    destruct Hstep as [-> ->]. by iFrame.
  Qed.

  Corollary execute_closed key s rs out next :
    supported c pool -> run_import c key s = (out,next) ->
    hold key -∗ state s rs None ==∗ hold key ∗ state (closed out next) rs (pending out).
  Proof.
    iIntros (Hok Hnext) "Hkey Hw".
    iMod (execute _ _ _ _ _ Hok Hnext with "Hkey Hw") as "[$ H]".
    iApply (release_root with "H").
  Qed.
End Implementation.
