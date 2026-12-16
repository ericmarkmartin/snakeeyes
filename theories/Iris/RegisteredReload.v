From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects CacheProgram CacheProfile
  HookProgram HookReload ReloadProgram.
From SnakeEyes.Iris Require Import Contract Argument Loan LoanFrame ScalarLoan ResultLoan
  Ownership RegisteredStorage RegisteredReply RegisteredCache CacheAssembly RegisteredHook
  HookRunner HookReload CountedTransition Realization RealizeEffects.

Section Assembly.
  Context {S : Type} `{Countable Id}.
  Variable c : callbacks S Id.
  Variable pool : object_heap Id.
  Local Notation h := (imports c).
  Local Notation p := (cache_ops h).
  Local Notation m := (ReloadProgram.counted c).
  Local Notation key := (library_key c).
  Local Notation decode := (ReloadProgram.decode c).
  Local Notation method := (ReloadProgram.reload_method c).

  Definition supported :=
    RegisteredCache.supported p pool ∧ RegisteredHook.supported h pool ∧
    ready pool Some decode ∧ ready pool Some method.

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation hold := (root γ).
  Local Notation current := (registered γ pool η).
  Local Notation receive := (kept (hold key) hold).
  Local Notation read := (CacheAssembly.lookup (CacheProfile.profile p) (opened p γ pool η)
    (RegisteredCache.services p pool γ η)).
  Local Notation load := (HookRunner.bytes h pool γ η decode).
  Local Notation first := (HookRunner.entry h pool γ η).
  Local Notation dispatch := (answer γ pool η Some method).
  Local Notation release := (drop p γ pool η).

  Definition services := Entries read (reindex_binding load (λ _ : unit,library_name))
    dispatch release.
  Definition entry := HookReload.entry m services.
  Definition both := import_reload m services first.

  Theorem supplied :
    supported -> ⊢ primitives m current hold services.
  Proof.
    intros (Hcache & Hhook & Hd & Hcall).
    iSplit; first iApply (RegisteredCache.implement_lookup p pool γ η Hcache).
    iSplit.
    - iIntros "!>" ([] w) "Ha Hw".
      by iApply (HookRunner.implement_bytes h pool γ η decode Hhook Hd
        $! library_name w with "Ha Hw").
    - iSplit.
      + iApply (implement_reply γ pool η Some method (together hold hold) Hcall).
      + iApply (drop_ok p γ pool η).
  Qed.

  Lemma assembled : realized services.
  Proof.
    repeat apply conj.
    - apply CacheAssembly.realize_lookup, RegisteredCache.realize_services.
    - apply realize_reindex, HookRunner.realize_bytes.
    - apply realize_answer.
    - apply realize_counted.
  Qed.

  Theorem implement : supported ->
    ⊢ loan_operation current receive hold (reload m) entry.
  Proof.
    intros Hsafe. rewrite loan_frame.
    iApply (implement_reload m current hold services). iApply (supplied Hsafe).
  Qed.

  Theorem implement_both : supported ->
    ⊢ loan_operation current receive hold (counted_then_reload c) both.
  Proof.
    intros Hsafe. rewrite loan_frame.
    iApply (implement_through m current hold services first (first_counted c)).
    - iApply (supplied Hsafe).
    - iApply (HookRunner.implement h pool γ η (proj1 (proj2 Hsafe))).
  Qed.

  Lemma realize : realizable entry.
  Proof. apply realize_reload, assembled. Qed.

  Lemma realize_both : realizable both.
  Proof. apply realize_through; [apply assembled|apply HookRunner.realize]. Qed.
End Assembly.
