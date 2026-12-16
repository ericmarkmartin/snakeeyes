From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Objects Modules ImportCache
  ImportBytes CacheProgram CacheProfile ImportSurface ByteImportRunner.
From SnakeEyes.Iris Require Import Contract Effects Methods Ownership CountedTransition
  RegisteredReply RegisteredStorage RegisteredResult PrivateReply Loan ScalarLoan
  ObjectCall Publication DecodedLoan Realization ImportLedger ImportBytes.

Section Implementation.
  Context {S : Type} `{Countable Id}.
  Variable b : source S Id.
  Variable pool : object_heap Id.
  Local Notation c := (callbacks b).
  Local Notation p := (cache_ops c).
  Local Notation release := (release_value (module_ops (profile p))).

  Definition supported :=
    ImportLedger.supported c pool ∧ ready pool Some (decode_name b) ∧ lawful b.

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation hold := (root γ).
  Local Notation stored := (counted γ pool η).
  Local Notation current := (registered γ pool η).
  Local Notation public_state := (private_roots γ pool η).
  Local Notation convert := (answer γ pool η Some (decode_name b)).
  Local Notation direct := (ImportLedger.entry c pool γ η).
  Local Notation retire := (drop p γ pool η).

  Definition entry := decoded convert direct retire.

  Theorem implement :
    supported -> ⊢ loan_operation current scalar hold (with_name b) entry.
  Proof.
    intros (Hcache & Hd & _).
    iApply (decoded_loan current scalar hold hold convert direct retire
      (observe Some (decode_name b) (λ _,None)) _ release).
    - iApply (implement_reply γ pool η _ _ scalar Hd).
    - iApply (ImportLedger.counted_ok c pool γ η Hcache).
    - iApply (drop_ok p γ pool η).
  Qed.

  Lemma realize : realizable entry.
  Proof.
    apply realize_decoded; [apply realize_answer|apply ImportLedger.realize|apply realize_counted].
  Qed.

  Theorem run_entry input s rs :
    supported -> stored s rs None -∗
    Contract.run entry input (λ out, ∃ t, ⌜run_bytes b input s = (out,t)⌝ ∗
      returned γ pool η rs out t).
  Proof.
    iIntros (Hok) "Hw".
    iPoseProof (implement Hok $! input (s,rs) with "[] Hw") as "H"; first done.
    iApply (run_wand entry with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hstep) "[[_ Hout] Hw]".
    apply (ByteImportRunner.counted_ok b input s rs) in Hstep.
    destruct Hstep as [-> ->]. iExists (run_bytes b input s).2.
    iFrame. iPureIntro. by destruct (run_bytes b input s).
  Qed.

  Lemma hidden :
    supported -> ⊢ loan_operation public_state scalar hold
      (direct_bytes (bytes_profile b)) entry.
  Proof.
    intros Hok. iIntros "!>" (input s) "_ Hw". iDestruct "Hw" as (rs) "Hw".
    iPoseProof (run_entry input s rs Hok with "Hw") as "H".
    iApply (run_wand entry with "H"). iIntros (out) "H".
    iDestruct "H" as (t Hrun) "[Hout Hw]".
    iExists t. iFrame. iPureIntro.
    apply (runner_ok b input (proj2 (proj2 Hok)) s). by rewrite Hrun.
  Qed.

  Theorem publish {A V K} receive (resolve : binding Σ A text) (denotes : V -> option K -> Prop)
      owns (give : binding Σ (api_result Id Id) V) :
    supported ->
    loan_spec public_state receive scalar resolve -∗
    publication_spec public_state hold denotes owns give -∗
    direct_bytes_spec (bytes_profile b) public_state receive
      (owned_binding denotes owns (loan_binding resolve (publish_binding entry give))).
  Proof.
    iIntros (Hok) "Hresolve Hgive". iApply restrict_bytes.
    iApply (publish_loan public_state receive scalar hold resolve denotes owns give
      _ entry with "Hresolve Hgive []").
    iApply (hidden Hok).
  Qed.

  Theorem execute input s rs out next :
    supported -> run_bytes b input s = (out,next) ->
    stored s rs None ==∗ returned γ pool η rs out next.
  Proof.
    iIntros (Hok Hnext) "Hw".
    iPoseProof (run_entry input s rs Hok with "Hw") as "H".
    iMod (realize input _ with "H") as (r) "H".
    iDestruct "H" as (t Hrun) "H". rewrite Hnext in Hrun.
    by injection Hrun as -> ->.
  Qed.

  Corollary execute_closed input s rs out next :
    supported -> run_bytes b input s = (out,next) ->
    stored s rs None ==∗ stored (RegisteredResult.close p out next) rs (pending out).
  Proof.
    iIntros (Hok Hnext) "Hw".
    iMod (execute _ _ _ _ _ Hok Hnext with "Hw") as "H".
    iApply (release_root p γ pool η rs out next with "H").
  Qed.
End Implementation.
