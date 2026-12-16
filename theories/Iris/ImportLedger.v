From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects ImportLevel DirectImport RelativeNames
  CacheProgram ImportSurface ImportLedger Ledger CacheLedger.
From SnakeEyes.Iris Require Import Contract Effects Methods Ownership Loan ScalarLoan
  RegisteredStorage RegisteredReply RegisteredCache PrivateReply CountedTransition
  Realization DirectAssembly.

Section Implementation.
  Context {S : Type} `{Countable Id}.
  Variable c : callbacks S Id.
  Variable pool : object_heap Id.
  Local Notation p := (cache_ops c).

  Definition supported :=
    RegisteredCache.supported p pool ∧
    ready pool (λ _,None) (notify c) ∧ ready pool Some (fetch c).

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation hold := (root γ).
  Local Notation W := (world S Id).
  Local Notation current := (registered γ pool η).
  Local Notation public_state := (private_roots γ pool η).
  Local Notation call := (answer γ pool η).
  Local Notation increment := (copy γ pool η).
  Local Notation announce := (call (λ _,None) (notify c)).
  Local Notation loader := (call Some (fetch c)).
  Local Notation inst := (ImportSurface.counted c).
  Local Notation service := (services p pool γ η).
  Local Notation access := (opened p γ pool η).
  Local Notation stored := (CountedTransition.counted γ pool η).

  (* A reference increment records an additional occurrence in the
     ledger without a callback. Its input token establishes liveness. *)
  Lemma retain_ok : ⊢ loan_operation current hold hold retain increment.
  Proof.
    iIntros "!>" (x w) "Hx Hw".
    iAssert (⌜live pool x⌝)%I as %Hx.
    { iDestruct "Hw" as "[Hs _]". iApply (root_live with "Hs Hx"). }
    iApply (run_effect_frame with "Hx").
    iApply (run_answer γ pool η Some (λ x s,(Returned x,s)) (λ _,None) x w Hx with "Hw").
  Qed.

  Definition entry := execute inst access service increment announce loader.

  Theorem counted_ok : supported ->
    ⊢ loan_operation current hold hold (with_copy inst retain) entry.
  Proof.
    intros (Hcache & Ha & Hl).
    iApply (implement_execute_with inst access hold service increment announce loader retain current).
    - iApply (supplied p pool γ η Hcache).
    - iApply retain_ok.
    - iApply (implement_reply γ pool η _ _ hold Ha).
    - iApply (implement_reply γ pool η _ _ hold Hl).
  Qed.

  Lemma realize : realizable entry.
  Proof.
    apply realize_execute;
      [apply realize_services|apply realize_copy|apply realize_answer|apply realize_answer].
  Qed.

  (* This result specifies the ordinary callback state on both exits
     together with the exact number of caller-owned occurrences. The
     pending exception, when present, has its own occurrence. *)
  Theorem run_direct key s rs :
    supported -> hold key -∗ stored s rs None -∗
    run entry key (λ out,∃ t, ⌜direct_step (public c) key s out t⌝ ∗
      hold key ∗ success_refs hold out ∗ stored t (register rs (issued Some out)) (pending out)).
  Proof.
    iIntros (Hok) "Hkey Hw".
    iPoseProof (counted_ok Hok $! key (s,rs) with "Hkey Hw") as "H".
    iApply (run_wand entry with "H"). iIntros (out) "H".
    iDestruct "H" as ([t ts] Hcall) "[[Hkey Hout] Hw]".
    pose proof (track_direct c key s rs out t ts) as Hstep.
    rewrite right_id frame_register in Hstep. apply Hstep in Hcall as [Hrun ->].
    iExists t. by iFrame.
  Qed.

  (* Hiding the ledger gives a second, ordinary contract for exactly
     the same binding. *)
  Corollary hidden_ok : supported ->
    ⊢ loan_operation public_state hold hold (direct_step (public c)) entry.
  Proof.
    intros Hok. iIntros "!>" (key s) "Hkey Hw". iDestruct "Hw" as (rs) "Hw".
    iPoseProof (run_direct key s rs Hok with "Hkey Hw") as "H".
    iApply (run_wand entry with "H"). iIntros (out) "H".
    iDestruct "H" as (t Hrun) "(Hkey & Hout & Hw)".
    iExists t. by iFrame.
  Qed.
End Implementation.
