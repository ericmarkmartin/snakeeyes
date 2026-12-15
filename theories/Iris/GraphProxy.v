From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Collection Tracing
  SequenceStorage DictWalk DictStorage GraphExtension GraphProxy.
From SnakeEyes.Iris Require Import Contract Realization Ownership GraphHandles GraphIndicator
  GraphRoots GraphReplies CountedGraph DictWalk DictStorage DictionaryState DictionaryCount
  GraphExtension.
From SnakeEyes.Iris Require Import Reference Loan ObjectCall Publication RealizeEffects ProxyStorage.

Section Implementation.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable η κ δ : gname.
  Variable p : proxy_config Id.
  Local Notation state := (dictionary_world Id).
  Local Notation slot := (candidate p).
  Local Notation hold := (root γ).
  Local Notation receive := (graph_handle γ).
  Local Notation keep := (resources γ p).
  Local Notation count := (exact_state γ η κ δ p).
  Local Notation whole := (runtime γ η κ δ p).

  Local Notation select := (read_dictionary γ η κ (plan p)).
  Local Notation reply := (graph_reply γ δ (@Some Id)).
  Local Notation result := (api_result Id Id).
  Local Notation new_roots rs r := (with_return (@Some Id) rs r).
  Local Notation owned r := (reply_root γ (@Some Id) r).
  Local Notation denote := (@eq (option Id)).

  (* Inspect the current class and available storage before allocating.
     On failure no record is installed. A separate reply operation
     acquires the successful result or installs the pending exception. *)
  Definition build : binding Σ Id result.
  Proof.
    refine {| run := λ x Φ, run select x (λ r, match r with
      | Returned proxy => run (create γ) (proxy,record p x) (λ _, Φ r)
      | Raised _ => Φ r
      end) |}.
    iIntros (x Φ Ψ) "H Hk". iApply (run_wand select with "H").
    iIntros ([obj|e]) "H"; last by iApply "Hk".
    iApply (run_wand (create γ) with "H"). iIntros (_) "H". by iApply "Hk".
  Defined.
  Definition construct := loan_binding build reply.
  Definition handle := publish_binding construct publish_logical.
  Definition entry := owned_binding denote receive (E:=Id) handle.

  Lemma realize_build : realizable build.
  Proof.
    iIntros (x Φ) "H".
    iMod (realize_read_dictionary γ η κ (plan p) x _ with "H") as ([obj|e]) "H";
      last by iExists (Raised e).
    iMod (realize_create γ (obj,record p x) _ with "H") as (_) "H".
    by iExists (Returned obj).
  Qed.

  Lemma realize_construct : realizable construct.
  Proof. apply realize_loan; [apply realize_build|apply realize_graph_reply]. Qed.

  Lemma realize_handle : realizable handle.
  Proof.
    apply realize_publication; first apply realize_construct.
    iIntros (r Φ) "H". by iExists _.
  Qed.

  Lemma realize_entry : realizable entry.
  Proof. apply realize_owned, realize_handle. Qed.

  Lemma build_correct w rs x :
    live (heap w) x -> count w rs None -∗
    run build x (λ r, ⌜r = plan p w x⌝ ∗ count (after p w x) rs None)%I.
  Proof.
    iIntros (Hlive) "Hw".
    iApply (inspect γ η κ δ keep (plan p) x w rs None with "Hw"). iIntros "Hw".
    rewrite /after /plan. destruct (accepted p w x); last by iFrame.
    rewrite /reserve. case_bool_decide as Hfresh; last by iFrame.
    iApply (allocate γ η κ δ p w rs x _ Hfresh Hlive with "Hw"). iIntros "Hw". by iFrame.
  Qed.

  Lemma reply_current w rs x :
    count (after p w x) rs None -∗
    ⌜∀ y, reply_target (@Some Id) (plan p w x) = Some y -> live (heap (after p w x)) y⌝.
  Proof.
    iIntros "Hw". iDestruct (exceptions with "Hw") as %[Hbad Hoom].
    iPureIntro. rewrite /after /plan in Hbad Hoom *.
    destruct (accepted p w x); last by intros y [= <-].
    rewrite /reserve in Hoom *. case_bool_decide; last by intros y [= <-].
    intros y [= <-]. exists (record p x). by rewrite /object_at /heap /install /= lookup_insert_eq.
  Qed.

  Lemma construct_correct w rs x :
    hold x -∗ count w rs None -∗
    run construct x (λ r, ⌜r = plan p w x⌝ ∗ hold x ∗ owned r ∗
      count (after p w x) (new_roots rs r) (pending r))%I.
  Proof.
    iIntros "Hx Hw". iDestruct (root_current with "Hw Hx") as %Hlive.
    iPoseProof (build_correct w rs x Hlive with "Hw") as "H".
    iApply (run_wand build with "H"). iIntros (r) "[-> Hw]".
    iDestruct (reply_current w rs x with "Hw") as %Hreply.
    iPoseProof (counted_reply γ δ heap (table_resources η κ keep) (@Some Id)
      (after p w x) rs (plan p w x) Hreply with "Hw") as "H".
    iApply (run_wand reply with "H"). iIntros (out) "(-> & Hr & Hw)". by iFrame.
  Qed.

  Lemma proxy_correct (base : walk_model state Id Id) :
    ⊢ generic_proxy_spec (profile p base) whole receive entry.
  Proof.
    iIntros "!>" (arg x w) "[-> Hx] Hw". iDestruct "Hw" as (rs) "Hw".
    iPoseProof (construct_correct w rs x with "Hx Hw") as "H".
    iApply (run_wand construct with "H"). iIntros (r) "(-> & Hx & Hr & Hw)".
    iExists (plan p w x). iSplitL "Hr".
    { destruct (plan p w x) as [obj|e]; last done. iExists obj. by iFrame. }
    iExists (after p w x). iSplit.
    - iPureIntro. by apply construct_at.
    - iSplitL "Hx"; first by iFrame. by iExists _.
  Qed.

  (* The logical caller receives the same optional handle relation as
     the C binding. This stronger rule retains the exact root count. *)
  Lemma perform w rs x :
    hold x -∗ count w rs None ==∗
    ∃ out v, ⌜out = plan p w x⌝ ∗ result_reference denote receive out v ∗ hold x ∗
      count (after p w x) (new_roots rs out) (pending out).
  Proof.
    iIntros "Hx Hw". iPoseProof (construct_correct w rs x with "Hx Hw") as "H".
    iMod (realize_construct x _ with "H") as (out ->) "(Hx & Hr & Hw)".
    iModIntro. iExists (plan p w x). destruct (plan p w x) as [obj|e].
    - iExists (Some obj). iFrame "Hx Hw". iSplit; first done. iExists obj. by iFrame.
    - iExists None. by iFrame.
  Qed.

  Lemma perform_known w rs x r :
    plan p w x = r -> hold x -∗ count w rs None ==∗
    hold x ∗ owned r ∗ count (commit p w x r) (new_roots rs r) (pending r).
  Proof.
    iIntros (Hplan) "Hx Hw".
    iMod (perform w rs x with "Hx Hw") as (out v ->) "(Hv & Hx & Hw)".
    iEval (rewrite /after Hplan) in "Hw". iEval (rewrite Hplan) in "Hv".
    iModIntro. iFrame "Hx Hw". destruct r as [obj|e]; last done.
    iDestruct (reference_exact with "Hv") as "[_ Hroot]". done.
  Qed.
End Implementation.
