From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects SequenceStorage
  DictWalk DictStorage IdentityTable DictStorageLookup GraphProxy Lookup LookupProgram ProxyIndex.
From SnakeEyes.Iris Require Import Contract Effects Argument Loan Ownership Reference
  GraphHandles GraphIndicator GraphReplies GraphRoots CountedGraph DictionaryState
  DictionaryCount ProxyStorage Realization RealizeEffects.
From SnakeEyes.Iris Require Import Publication OperatorPhase ItemCalls RequiredItem
  FilteredLookup ExceptionFilter LookupPresence Lookup ProxyDispatch LogicalLookup IndexState.
From SnakeEyes.Iris Require Import ProxyIndex IndexLookup LogicalRun.

Section Calls.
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
  Local Notation getter := (read γ η κ δ p key_error).
  Local Notation lookup := (optional γ η κ δ p key_error).
  Local Notation presence_api := (presence_call γ η κ δ p key_error).
  Local Notation names := (λ (_ : full) (_ : Id), True).
  Variable w : dictionary_world Id.
  Variable rs : gmultiset Id.
  Variable x y k : Id.
  Hypothesis Hsource : GraphProxy.target p w x = Some y.
  Hypothesis Hexact : exact_table w y = true.
  Local Notation base := ((w,rs)).
  Local Notation value := (value_at w y k).
  Local Notation next := ((w,retain rs value)).

  Lemma run_hit v :
    value = Some v ->
    hold x -∗ hold k -∗ store base None -∗
    run (raw_get getter) (x,k) (λ answer, ⌜answer = Some v⌝ ∗ hold x ∗ hold k ∗ hold v ∗
      store (w,rs ⊎ {[+ v +]}) None)%I.
  Proof.
    intros Hvalue. have Hrun := read_at script x k base.
    rewrite (hit p key_error w rs x y k v Hsource Hexact Hvalue) in Hrun.
    iApply (logical_get_at semantics store hold x k base getter _ _ Hrun with "[]").
    iApply (get_call_ok γ η κ δ p key_error names).
  Qed.

  Lemma run_miss :
    value = None ->
    hold x -∗ hold k -∗ store base None -∗
    run (raw_get getter) (x,k) (λ answer, ⌜answer = None⌝ ∗ hold x ∗ hold k ∗
      store base (Some key_error))%I.
  Proof.
    intros Hvalue. have Hrun := read_at script x k base.
    rewrite (Runtime.ProxyIndex.miss p key_error w rs x y k Hsource Hexact Hvalue) in Hrun.
    iIntros "Hx Hk Hw".
    iPoseProof (logical_get_at semantics store hold x k base getter _ _ Hrun
      with "[] Hx Hk Hw") as "H".
    - iApply (get_call_ok γ η κ δ p key_error names).
    - iApply (run_wand with "H"). by iIntros (answer) "($ & $ & $ & _ & $)".
  Qed.

  Lemma run_optional :
    hold x -∗ hold k -∗ store base None -∗
    run (raw_optional lookup) (x,k) (λ answer,
      ⌜answer = (optional_status (E:=Id) (Returned value),value)⌝ ∗ hold x ∗ hold k ∗
      accepted_ref hold value ∗ store next None)%I.
  Proof.
    have Hrun := optional_at script x k base.
    rewrite (current p key_error w rs x y k Hsource Hexact) in Hrun.
    iApply (logical_optional_at semantics store hold x k base lookup _ _ Hrun with "[]").
    iApply (optional_call_ok γ η κ δ p key_error names).
  Qed.

  Lemma run_presence policy :
    hold x -∗ hold k -∗ store base None -∗
    run (presence_api policy) (x,k) (λ answer,
      ⌜answer = Returned (has_key w y k)⌝ ∗ hold x ∗ hold k ∗ store base None)%I.
  Proof.
    have Hrun := check_at script policy x k base.
    rewrite (checked p key_error w rs x y k policy Hsource Hexact) in Hrun.
    iApply (logical_presence_at semantics store hold x k base policy
      (presence_api policy) _ _ Hrun with "[]").
    iApply (presence_call_ok γ η κ δ p key_error names).
  Qed.

  Lemma acquire v :
    value = Some v ->
    hold x -∗ hold k -∗ store base None ==∗
    hold x ∗ hold k ∗ hold v ∗ store (w,rs ⊎ {[+ v +]}) None.
  Proof.
    iIntros (Hvalue) "Hx Hk Hw".
    iPoseProof (run_hit v Hvalue with "Hx Hk Hw") as "H".
    iMod (realize_raw_get _ (realize_read γ η κ δ p key_error) (x,k) _
      with "H") as (answer) "[_ H]". by iFrame.
  Qed.

  Lemma raise_missing :
    value = None ->
    hold x -∗ hold k -∗ store base None ==∗
    hold x ∗ hold k ∗ store base (Some key_error).
  Proof.
    iIntros (Hvalue) "Hx Hk Hw".
    iPoseProof (run_miss Hvalue with "Hx Hk Hw") as "H".
    iMod (realize_raw_get _ (realize_read γ η κ δ p key_error) (x,k) _
      with "H") as (answer) "[_ H]". by iFrame.
  Qed.

  Lemma acquire_optional :
    hold x -∗ hold k -∗ store base None ==∗
    hold x ∗ hold k ∗ accepted_ref hold value ∗ store next None.
  Proof.
    iIntros "Hx Hk Hw".
    iPoseProof (run_optional with "Hx Hk Hw") as "H".
    iMod (realize_raw_optional _ (realize_optional γ η κ δ p key_error) (x,k) _
      with "H") as (answer) "[_ H]". by iFrame.
  Qed.

  (* Presence releases the newly acquired reference even when the
     stored value is itself the backing dictionary. *)
  Lemma presence_result policy :
    hold x -∗ hold k -∗ store base None ==∗
    ∃ answer, ⌜answer = Returned (has_key w y k) ∧
      presence semantics Item x k base policy answer base⌝ ∗
      hold x ∗ hold k ∗ store base None.
  Proof.
    iIntros "Hx Hk Hw".
    iPoseProof (run_presence policy with "Hx Hk Hw") as "H".
    iMod (realize_presence_call γ η κ δ p key_error policy (x,k) _ with "H")
      as (answer ->) "H". iModIntro. iExists _. iFrame. iPureIntro. split; first done.
    have Hrun := check_at script policy x k base.
    rewrite (checked p key_error w rs x y k policy Hsource Hexact) in Hrun.
    by apply (proj2 (Hrun _ _)).
  Qed.
End Calls.
