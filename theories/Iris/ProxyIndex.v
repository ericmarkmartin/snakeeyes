From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects SequenceStorage
  DictWalk DictStorage IdentityTable DictStorageLookup GraphProxy Lookup LookupProgram ProxyIndex.
From SnakeEyes.Iris Require Import Contract Effects Argument Loan Ownership Reference
  GraphHandles GraphIndicator GraphReplies GraphRoots CountedGraph DictionaryState
  DictionaryCount ProxyStorage Realization RealizeEffects.
From SnakeEyes.Iris Require Import Publication OperatorPhase ItemCalls RequiredItem
  FilteredLookup ExceptionFilter LookupPresence Lookup ProxyDispatch LogicalLookup IndexState.

Section Implementation.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable η κ δ : gname.
  Variable p : proxy_config Id.
  Variable key_error : Id.
  Local Notation hold := (root γ).
  Local Notation script := (program p key_error).
  Local Notation store := (index_state γ η κ δ p key_error).
  Local Notation semantics := (model script).

  Definition projection (w : dictionary_world Id) (a : Id * Id) : api_result (option Id) Id :=
    Returned (value_at w a.1 a.2).
  Definition search := loan_binding (read_dictionary γ η κ projection) (graph_reply γ δ id).
  Definition fail (e : Id) : binding Σ (Id * Id) (api_result Id Id) :=
    reindex_binding (graph_reply γ δ Some) (λ _, Raised e).
  Local Notation missing := (fail key_error).
  Local Notation fallback := (fail (type_error p)).
  Local Notation cleanup := (clear_error γ δ (Id:=Id) (Σ:=Σ)).
  Local Notation drop := (discard_hit γ (Id:=Id) (Σ:=Σ)).

  Definition read := getter (exact script) (target script) store search missing fallback.
  Definition optional := ProxyDispatch.optional (exact script) (other script)
    (target script) store search missing fallback cleanup.
  Definition getter_call := get_entry hold read.
  Definition optional_call := optional_entry hold optional.
  Definition presence_call := presence_entry optional drop cleanup.

  Lemma realize_search : realizable search.
  Proof. apply realize_loan; [apply realize_read_dictionary|apply realize_graph_reply]. Qed.
  Lemma realize_fail e : realizable (fail e).
  Proof. apply realize_reindex, realize_graph_reply. Qed.
  Lemma realize_read : realizable read.
  Proof. apply realize_getter; [apply realize_search|apply realize_fail|apply realize_fail]. Qed.
  Lemma realize_optional : realizable optional.
  Proof.
    apply realize_optional_lookup; [apply realize_search|apply realize_fail|
      apply realize_fail|apply realize_clear_error].
  Qed.
  Lemma realize_getter_call : realizable getter_call.
  Proof. apply realize_get_entry, realize_read. Qed.
  Lemma realize_optional_call : realizable optional_call.
  Proof. apply realize_optional_entry, realize_optional. Qed.
  Lemma realize_presence_call policy : realizable (presence_call policy).
  Proof.
    apply realize_presence_entry; [apply realize_optional|apply realize_discard_hit|].
    intros. apply realize_clear_error.
  Qed.

  Lemma search_ok :
    ⊢ probe_spec search (tables script) (exact script) store no_loan hold hold.
  Proof.
    iIntros "!>" (x k [w rs] _) "_ Hk Hw".
    iApply (project γ η κ δ p key_error projection (w,rs) None (x,k) with "Hw").
    iIntros "Hw".
    iAssert ⌜∀ v, reply_target id (projection w (x,k)) = Some v -> live (heap w) v⌝%I
      as %Hlive.
    { iIntros (v Hv). by iApply (hit_live γ η κ δ p key_error (w,rs) None x k v Hv with "Hw"). }
    iPoseProof (reply γ η κ δ p key_error id (w,rs) (projection w (x,k))
      Hlive with "Hw") as "H".
    iApply (run_wand with "H"). iIntros (r) "(-> & Hr & Hw)".
    iExists (w,retain rs (value_at w x k)). iFrame "Hk".
    iSplit; first done.
    rewrite /projection /=. destruct (value_at w x k); by iFrame.
  Qed.

  Lemma raise_error s a e (Φ : api_result Id Id -> iProp Σ) :
    live (heap s.1) e ->
    store s None -∗ (store s (Some e) -∗ Φ (Raised e)) -∗ run (fail e) a Φ.
  Proof.
    iIntros (Hlive) "Hw Hk".
    have Hreply : ∀ v, reply_target Some (Raised e) = Some v -> live (heap s.1) v
      by intros v [= <-].
    iPoseProof (reply γ η κ δ p key_error Some s (Raised e) Hreply with "Hw") as "H".
    iApply (run_wand (graph_reply γ δ Some) with "H"). iIntros (r) "(-> & _ & Hw)".
    iApply "Hk". by destruct s.
  Qed.

  Lemma missing_ok :
    ⊢ item_call_spec store no_loan hold hold (λ x k, reject (LookupProgram.miss script x k)) missing.
  Proof.
    iIntros "!>" (x k s) "_ Hk Hw".
    iDestruct (key_live with "Hw") as %Hlive.
    iApply (raise_error s (x,k) key_error _ Hlive with "Hw").
    iIntros "Hw". iExists s. iFrame. iPureIntro. by exists key_error.
  Qed.

  Lemma fallback_ok :
    ⊢ item_call_spec store no_loan hold hold (get (other script) Item) fallback.
  Proof.
    iIntros "!>" (x k s) "_ Hk Hw".
    iDestruct (error_live with "Hw") as %Hlive.
    iApply (raise_error s (x,k) (type_error p) _ Hlive with "Hw").
    iIntros "Hw". iExists s. by iFrame.
  Qed.

  Lemma clear_ok :
    ⊢ exception_clear_spec store (is_missing (other script) Item)
      (clear_missing (other script)) cleanup.
  Proof.
    iIntros "!>" (e s _) "Hw".
    iApply (clear_installed γ η κ δ p key_error s e with "Hw").
    iIntros "Hw". iExists s. by iFrame.
  Qed.

  Lemma discard_ok : ⊢ discard_spec semantics store hold drop.
  Proof.
    iIntros "!>" (v s) "Hv Hw".
    iApply (discard_owned γ η κ δ p key_error s v with "Hv Hw").
    iIntros "Hw". iExists (s.1,s.2 ∖ {[+ v +]}). by iFrame.
  Qed.

  Lemma notify_ok policy : ⊢ report_spec semantics store policy cleanup.
  Proof.
    iIntros "!>" (e s _) "Hw".
    iApply (clear_installed γ η κ δ p key_error s e with "Hw").
    iIntros "Hw". iExists s. by iFrame.
  Qed.
End Implementation.
