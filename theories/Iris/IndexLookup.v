From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects SequenceStorage
  DictWalk DictStorage IdentityTable DictStorageLookup GraphProxy Lookup LookupProgram ProxyIndex.
From SnakeEyes.Iris Require Import Contract Effects Argument Loan Ownership Reference
  GraphHandles GraphIndicator GraphReplies GraphRoots CountedGraph DictionaryState
  DictionaryCount ProxyStorage Realization RealizeEffects.
From SnakeEyes.Iris Require Import Publication OperatorPhase ItemCalls RequiredItem
  FilteredLookup ExceptionFilter LookupPresence Lookup ProxyDispatch LogicalLookup IndexState.
From SnakeEyes.Iris Require Import ProxyIndex.

Section API.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable η κ δ : gname.
  Variable p : proxy_config Id.
  Variable key_error : Id.
  Local Notation full := (snapshot (Id:=Id)).
  Local Notation hold := (root γ).
  Local Notation script := (program p key_error).
  Local Notation store := (index_state γ η κ δ p key_error).
  Local Notation semantics := (model script).
  Local Notation receive := (logical_handle hold).
  Local Notation borrow := (pair_loan hold hold).
  Local Notation probe := (search γ η κ δ (Id:=Id) (Σ:=Σ)).
  Local Notation missing := (fail γ δ key_error).
  Local Notation fallback := (fail γ δ (type_error p)).
  Local Notation cleanup := (clear_error γ δ (Id:=Id) (Σ:=Σ)).
  Local Notation drop := (discard_hit γ (Id:=Id) (Σ:=Σ)).
  Local Notation getter := (read γ η κ δ p key_error).
  Local Notation lookup := (optional γ η κ δ p key_error).
  Local Notation get_api := (getter_call γ η κ δ p key_error).
  Local Notation optional_api := (optional_call γ η κ δ p key_error).
  Local Notation presence_api := (presence_call γ η κ δ p key_error).
  Variable unicode : full -> Id -> Prop.

  Lemma read_ok : ⊢ strong_get_spec semantics Item store unicode borrow hold getter.
  Proof.
    iApply (get_ok (tables script) (LookupProgram.miss script) (exact script)
      (other script) (target script) store unicode hold probe missing fallback with "[] [] []").
    - iApply search_ok.
    - iApply missing_ok.
    - iApply fallback_ok.
  Qed.

  Lemma lookup_ok : ⊢ strong_lookup_spec semantics Item store unicode borrow hold lookup.
  Proof.
    iApply (optional_ok (tables script) (LookupProgram.miss script) (exact script)
      (other script) (target script) store unicode hold probe missing fallback cleanup
      with "[] [] [] []").
    - iApply search_ok.
    - iApply missing_ok.
    - iApply fallback_ok.
    - iApply clear_ok.
  Qed.

  Lemma get_call_ok : ⊢ get_spec semantics store receive unicode Item get_api.
  Proof.
    iApply (get_entry_ok semantics Item store unicode hold getter with "[]").
    iApply read_ok.
  Qed.

  Lemma optional_call_ok : ⊢ optional_spec semantics store receive unicode Item optional_api.
  Proof.
    iApply (optional_entry_ok semantics Item store unicode hold lookup with "[]").
    iApply lookup_ok.
  Qed.

  Lemma presence_call_ok policy :
    ⊢ presence_spec semantics store receive unicode Item policy (presence_api policy).
  Proof.
    iApply (presence_entry_ok semantics Item store unicode hold lookup drop cleanup
      policy with "[] [] []").
    - iApply lookup_ok.
    - iApply discard_ok.
    - iApply notify_ok.
  Qed.
End API.
