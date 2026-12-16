From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Text CacheProgram HookProgram
  HookBody HookNotice NoticeProgram.
From SnakeEyes.Iris Require Import Contract Methods Loan LoanFrame ScalarLoan Ownership
  RegisteredReply RegisteredStorage RegisteredHook RegisteredCall RegisteredResult PrivateReply
  CountedTransition HookNotice HookRunner Realization.

Section Notice.
  Context {S : Type} `{Countable Id}.
  Variable c : callbacks S Id.
  Variable pool : object_heap Id.
  Local Notation h := (imports c).
  Local Notation key := (warnings c).
  Local Notation route := (report c).
  Local Notation none := (λ _ : unit,@None Id).

  Definition available (r : reporter S Id) :=
    match r with
    | Direct f => ready pool none (λ _ : Id,f)
    | Python get call => ready pool Some get ∧ ready pool none call
    end.
  Definition supported :=
    RegisteredHook.supported h pool ∧ ready pool Some (decode c) ∧ available route.

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation hold := (root γ).
  Local Notation current := (registered γ pool η).
  Local Notation reply := (answer γ pool η).
  Local Notation first := (HookRunner.entry h pool γ η).
  Local Notation release := (drop (cache_ops h) γ pool η).
  Local Notation import := (HookRunner.bytes h pool γ η (decode c)).
  Local Notation source := (kept (hold key) scalar).
  Local Notation state := (CountedTransition.counted γ pool η).
  Local Notation result := (returned γ pool η).

  Definition notice (r : reporter S Id) :=
    match r with
    | Direct f => reply none (λ _ : Id,f)
    | Python get call => show_entry first (reply Some get) (reply none call) release
    end.
  Definition entry := prefix_entry key (notice route) import.

  Lemma notice_ok r :
    RegisteredHook.supported h pool -> available r ->
    ⊢ loan_operation current hold scalar (detailed c r) (notice r).
  Proof.
    intros Hsafe. destruct r as [f|get call].
    - intros Hf. iApply (implement_reply γ pool η none (λ _ : Id,f) hold Hf).
    - intros [Hg Hc]. iApply (implement_show (HookProgram.counted h) current hold
        first (reply Some get) (reply none call) release (observe Some get (λ _,None))
        (observe none call (λ _,None))).
      + iApply (HookRunner.implement h pool γ η Hsafe).
      + iApply (implement_reply γ pool η Some get hold Hg).
      + iApply (implement_reply γ pool η none call hold Hc).
      + iApply (drop_ok (cache_ops h) γ pool η).
  Qed.

  Theorem implement :
    supported -> ⊢ loan_operation current source hold (precise c) entry.
  Proof.
    intros (Hsafe & Hd & Hroute).
    iApply (prefix_with_key current hold scalar hold key (detailed c route)
      (import_bytes (HookProgram.counted h) (observe Some (decode c) (λ _,None)))
      (notice route) import).
    - iApply (notice_ok route Hsafe Hroute).
    - iApply (HookRunner.implement_bytes h pool γ η (decode c) Hsafe Hd).
  Qed.

  Lemma realize_notice r : realizable (notice r).
  Proof.
    destruct r; first apply realize_answer.
    apply realize_show; [apply HookRunner.realize|apply realize_answer|apply realize_answer|
      apply realize_counted].
  Qed.

  Lemma realize : realizable entry.
  Proof. apply realize_with_key; [apply realize_notice|apply HookRunner.realize_bytes]. Qed.

  Lemma hidden :
    supported ->
    ⊢ loan_operation (private_roots γ pool η) source hold (ordinary c) entry.
  Proof.
    intros Hsafe. iApply (hide γ pool η source (ordinary c) (precise c) entry (account c)).
    iApply (implement Hsafe).
  Qed.

  Theorem execute input s rs out t :
    supported -> NoticeProgram.run c input s = (out,t) ->
    hold key -∗ state s rs None ==∗ hold key ∗ result rs out t.
  Proof.
    iIntros (Hsafe Hnext) "Hkey Hw".
    iMod (RegisteredCall.execute γ pool η source (ordinary c) (precise c) entry (account c)
      input (NoticeProgram.run c input) s rs out t realize (run_ok c input)
      Hnext with "[] [Hkey] Hw") as "[[$ _] $]"; [iApply (implement Hsafe)|by iFrame|done].
  Qed.

  Corollary execute_closed input s rs out t :
    supported -> NoticeProgram.run c input s = (out,t) ->
    hold key -∗ state s rs None ==∗ hold key ∗
      state (close (cache_ops h) out t) rs (pending out).
  Proof.
    iIntros (Hsafe Hnext) "Hkey Hw".
    iMod (execute input s rs out t Hsafe Hnext with "Hkey Hw") as "[$ H]".
    iApply (release_root _ γ pool η rs out t with "H").
  Qed.
End Notice.
