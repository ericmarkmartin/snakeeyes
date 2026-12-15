From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Dictionary Lookup LookupProgram.
From SnakeEyes.Iris Require Import Contract Effects Loan ItemCalls RequiredItem
  OperatorPhase Ownership Publication Lookup FilteredLookup LookupPresence ExceptionFilter
  GraphTransition PoolCall ProxyDispatch LogicalLookup Realization.

(* Interpret an item program over a fixed graph. Every object in this
   profile, including each exception, is reserved before running code.
   The callback, clear, discard and notify steps update the world. *)
Section Implementation.
  Context `{Countable Id, !objectsG Σ Id} {W : Type} `{!ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable pool : object_heap Id.
  Variable η : gname.
  Variable p : lookup_program W Id Id.
  Local Notation runtime := (state (W:=W) γ pool η).
  Local Notation hold := (root γ).
  Local Notation receive := (logical_handle hold).
  Local Notation borrow := (pair_loan hold hold).
  Local Notation inspect := (invoke γ pool η (probe p) id).
  Local Notation missing := (invoke γ pool η (absent p) Some).
  Local Notation fallback := (invoke γ pool η (slot p Item) Some).
  Local Notation cleanup := (dismiss γ pool η (clear p)).
  Local Notation drop := (discard γ pool η (release p)).
  Local Notation report := (dismiss γ pool η (notify p)).
  Local Notation semantics := (model p).

  Definition lookup := ProxyDispatch.optional (exact p) (other p) (target p)
    runtime inspect missing fallback cleanup.
  Definition read := getter (exact p) (target p) runtime inspect missing fallback.
  Definition get_call := get_entry hold read.
  Definition optional_call := optional_entry hold lookup.
  Definition presence_call := presence_entry lookup drop report.

  Lemma realize_read : realizable read.
  Proof. apply realize_getter; apply realize_invoke. Qed.
  Lemma realize_lookup : realizable lookup.
  Proof. apply realize_optional_lookup; try apply realize_invoke. apply realize_dismiss. Qed.
  Lemma realize_get_call : realizable get_call.
  Proof. apply realize_get_entry, realize_read. Qed.
  Lemma realize_optional_call : realizable optional_call.
  Proof. apply realize_optional_entry, realize_lookup. Qed.
  Lemma realize_presence_call policy : realizable (presence_call policy).
  Proof.
    apply realize_presence_entry; [apply realize_lookup|apply realize_discard|].
    intros. apply realize_dismiss.
  Qed.

  Variable unicode : W -> Id -> Prop.
  Hypothesis Hlive : ∀ x, live pool x.

  Lemma probe_ok : ⊢ probe_spec inspect (tables p) (exact p) runtime no_loan hold hold.
  Proof.
    iIntros "!>" (x k w _) "_ Hk Hw".
    iApply (invoke_total γ pool η (probe p) id (x,k) w _ Hlive with "Hw").
    iIntros "Hw Hr". iExists (probe p (x,k) w).2. iFrame "Hw".
    iSplit; first done. iFrame "Hk". destruct (probe p (x,k) w) as [[v|e] after]; by iFrame.
  Qed.

  Lemma missing_ok :
    ⊢ item_call_spec runtime no_loan hold hold (λ x k, reject (miss p x k)) missing.
  Proof.
    iIntros "!>" (x k w) "_ Hk Hw".
    iApply (invoke_total γ pool η (absent p) Some (x,k) w _ Hlive with "Hw").
    iIntros "Hw _". iExists (fault p (x,k) w).2. iFrame.
    iPureIntro. by exists (fault p (x,k) w).1.
  Qed.

  Lemma fallback_ok :
    ⊢ item_call_spec runtime no_loan hold hold (get (other p) Item) fallback.
  Proof.
    iIntros "!>" (x k w) "_ Hk Hw".
    iApply (invoke_total γ pool η (slot p Item) Some (x,k) w _ Hlive with "Hw").
    iIntros "Hw Hr". iExists (slot p Item (x,k) w).2. iFrame "Hw".
    iSplit; first done. iFrame "Hk".
    destruct (slot p Item (x,k) w) as [[v|e] after]; by iFrame.
  Qed.

  Lemma clear_ok :
    ⊢ exception_clear_spec runtime (is_missing (other p) Item)
      (clear_missing (other p)) cleanup.
  Proof.
    iIntros "!>" (e w _) "Hw".
    iApply (run_dismiss γ pool η (clear p) e w with "Hw").
    iIntros "Hw". iExists (clear p e w). by iFrame.
  Qed.

  Lemma discard_ok : ⊢ discard_spec semantics runtime hold drop.
  Proof.
    iIntros "!>" (v w) "Hv Hw".
    iApply (run_discard γ pool η (release p) v w with "Hv Hw").
    iIntros "Hw". iExists (release p v w). by iFrame.
  Qed.

  Lemma notify_ok policy : ⊢ report_spec semantics runtime policy report.
  Proof.
    iIntros "!>" (e w _) "Hw".
    iApply (run_dismiss γ pool η (notify p) e w with "Hw").
    iIntros "Hw". iExists (notify p e w). by iFrame.
  Qed.

  Lemma read_ok : ⊢ strong_get_spec semantics Item runtime unicode borrow hold read.
  Proof.
    iApply (get_ok (tables p) (miss p) (exact p) (other p) (target p)
      runtime unicode hold inspect missing fallback with "[] [] []").
    - iApply probe_ok.
    - iApply missing_ok.
    - iApply fallback_ok.
  Qed.

  Lemma lookup_ok : ⊢ strong_lookup_spec semantics Item runtime unicode borrow hold lookup.
  Proof.
    iApply (optional_ok (tables p) (miss p) (exact p) (other p) (target p)
      runtime unicode hold inspect missing fallback cleanup with "[] [] [] []").
    - iApply probe_ok.
    - iApply missing_ok.
    - iApply fallback_ok.
    - iApply clear_ok.
  Qed.

  Lemma get_call_ok : ⊢ get_spec semantics runtime receive unicode Item get_call.
  Proof.
    iApply (get_entry_ok semantics Item runtime unicode hold read with "[]").
    iApply read_ok.
  Qed.

  Lemma optional_call_ok : ⊢ optional_spec semantics runtime receive unicode Item optional_call.
  Proof.
    iApply (optional_entry_ok semantics Item runtime unicode hold lookup with "[]").
    iApply lookup_ok.
  Qed.

  Lemma presence_call_ok policy :
    ⊢ presence_spec semantics runtime receive unicode Item policy (presence_call policy).
  Proof.
    iApply (presence_entry_ok semantics Item runtime unicode hold lookup drop report
      policy with "[] [] []").
    - iApply lookup_ok.
    - iApply discard_ok.
    - iApply notify_ok.
  Qed.
End Implementation.
