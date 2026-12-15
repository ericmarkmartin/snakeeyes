From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects SequenceStorage
  DictWalk DictStorage IdentityTable DictStorageLookup GraphProxy Lookup LookupProgram ProxyIndex.
From SnakeEyes.Iris Require Import Contract Effects Argument Loan Ownership Reference
  GraphHandles GraphIndicator GraphReplies GraphRoots CountedGraph DictionaryState
  DictionaryCount ProxyStorage Realization RealizeEffects.

Section Storage.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable η κ δ : gname.
  Variable p : proxy_config Id.
  Variable key_error : Id.
  Local Notation full := (snapshot (Id:=Id)).
  Local Notation hold := (root γ).
  Local Notation count := (exact_state γ η κ δ p).
  Local Notation keep := (resources γ p).
  Local Notation extra := (table_resources η κ keep).

  (* The indicator contributes a root only while it is occupied. The
     error reserves stay pinned regardless of the current indicator. *)
  Definition index_state (s : full) err :=
    (count s.1 s.2 err ∗ hold key_error ∗ ⌜key_error ≠ type_error p⌝)%I.
  Local Notation store := index_state.

  Lemma key_live s err : store s err -∗ ⌜live (heap s.1) key_error⌝.
  Proof.
    iIntros "(Hs & Hkey & _)".
    by iApply (root_current γ η κ δ keep with "Hs Hkey").
  Qed.

  Lemma error_live s err : store s err -∗ ⌜live (heap s.1) (type_error p)⌝.
  Proof.
    iIntros "(Hs & _)".
    by iDestruct (exceptions γ η κ δ p with "Hs") as "[% _]".
  Qed.

  Lemma hit_live s err x k v :
    value_at s.1 x k = Some v -> store s err -∗ ⌜live (heap s.1) v⌝.
  Proof.
    iIntros (Hvalue) "[Hs _]". iDestruct (closed γ η κ δ keep with "Hs") as %Hclosed.
    iDestruct "Hs" as "(_ & _ & _ & _ & _ & %Hdict & _)".
    iPureIntro. exact (value_live s.1 x k v Hclosed Hdict Hvalue).
  Qed.

  Lemma project {A B} (f : dictionary_world Id -> A -> B) s err a (Φ : B -> iProp Σ) :
    store s err -∗ (store s err -∗ Φ (f s.1 a)) -∗ run (read_dictionary γ η κ f) a Φ.
  Proof.
    iIntros "[Hs Hreserve] Hk".
    iApply (inspect γ η κ δ keep f a s.1 s.2 err with "Hs").
    iIntros "Hs". iApply "Hk". by iFrame.
  Qed.

  Lemma reply {A} (object : A -> option Id) s (out : api_result A Id) :
    (∀ v, reply_target object out = Some v -> live (heap s.1) v) ->
    store s None -∗ run (graph_reply γ δ object) out (λ r,
      ⌜r = out⌝ ∗ reply_root γ object r ∗
      store (s.1,with_return object s.2 r) (pending r))%I.
  Proof.
    iIntros (Hlive) "[Hs Hreserve]".
    iPoseProof (counted_reply γ δ heap extra object s.1 s.2 out Hlive with "Hs") as "H".
    iApply (run_wand with "H"). iIntros (r) "($ & $ & Hs)". by iFrame.
  Qed.

  Definition clear_error : binding Σ Id unit :=
    reindex_binding (graph_clear γ δ) (λ _, tt).
  Definition discard_hit : binding Σ Id unit := reindex_binding (graph_drop γ) Some.

  Lemma realize_clear_error : realizable clear_error.
  Proof. apply realize_reindex, realize_clear. Qed.
  Lemma realize_discard_hit : realizable discard_hit.
  Proof. apply realize_reindex, realize_drop. Qed.

  Lemma clear_installed s e (Φ : unit -> iProp Σ) :
    store s (Some e) -∗ (store s None -∗ Φ tt) -∗ run clear_error e Φ.
  Proof.
    iIntros "[[Hs [He Hrest]] Hreserve] Hk".
    iApply (run_clear_installed γ δ (heap s.1) (s.2 ⊎ {[+ e +]}) e with "Hs He").
    iIntros "Hs He". iEval (rewrite (acquired s.2 e)) in "Hs".
    iApply "Hk". by iFrame.
  Qed.

  Lemma discard_owned s v (Φ : unit -> iProp Σ) :
    hold v -∗ store s None -∗ (store (s.1,s.2 ∖ {[+ v +]}) None -∗ Φ tt) -∗
    run discard_hit v Φ.
  Proof.
    iIntros "Hv [[Hs Hrest] Hreserve] Hk".
    iApply (run_drop γ (heap s.1) s.2 v with "Hs Hv").
    iIntros "Hs". iApply "Hk". by iFrame.
  Qed.
End Storage.
