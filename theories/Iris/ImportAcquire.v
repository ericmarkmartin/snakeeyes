From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects OnError Modules ImportCache
  RelativeNames ImportLevel DirectImport CacheStatus CacheConfirmation.
From SnakeEyes.Iris Require Import Contract Effects Argument Methods Loan OperatorPhase
  ScalarLoan ResultLoan CacheConfirm CacheRetirement SuccessLoan OnError LengthConversion
  Realization RealizeEffects Consumption ImportReview ImportLoad.

Section Acquire.
  Context {Σ : gFunctors} {W O P E : Type}.
  Variable m : importer W O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation reg := (registry (resolution m)).
  Local Notation release := (release_value (module_ops reg)).
  Local Notation both := (together hold hold).
  Local Notation maybe := (accepted_ref hold).

  Variable read : binding Σ O (api_result (option O) E).
  Variable inspect : binding Σ (O * O) (api_result (option O) E).
  Variable fetch : binding Σ O (api_result O E).
  Variable drop : binding Σ O unit.
  Local Notation owned := (λ key x, hold key ∗ hold x)%I.
  Local Notation inspect_spec := (success_loan runtime both (λ a hit,hold a.1 ∗ maybe hit)%I
    (λ a,review m a.1 a.2) inspect).
  Local Notation fetch_spec := (success_loan runtime hold owned (load m) fetch).

  Definition reloaded := result_entry inspect (reindex_binding (retry_entry fetch)
    (λ a : (O * O) * option O,(a.1.1,a.2))).

  Lemma implement_reloaded :
    inspect_spec -∗ fetch_spec -∗
    success_loan runtime both (λ a,owned a.1) (λ a,confirm_or_load m a.1 a.2) reloaded.
  Proof.
    iIntros "#Hinspect #Hfetch".
    iPoseProof (implement_retry m runtime hold fetch with "Hfetch") as "#Hretry".
    iPoseProof (chain_success runtime both (λ a hit,hold a.1 ∗ maybe hit)%I
      (λ a,review m a.1 a.2) (λ a,retry m a.1) (λ a,owned a.1) inspect
      (reindex_binding (retry_entry fetch) (λ a : (O * O) * option O,(a.1.1,a.2)))
      with "Hinspect []") as "#Hreload".
    { iIntros "!>" ([[key old] hit] w) "Hargs Hw".
      by iApply ("Hretry" $! (key,hit) w with "Hargs Hw"). }
    iIntros "!>" ([key old] w) "Hargs Hw".
    iApply (run_wand with "(Hreload Hargs Hw)"). iIntros (out) "H".
    iDestruct "H" as (after Haction) "H". iExists after. iFrame.
    by iPureIntro; apply review_exact.
  Qed.

  Definition ignore_hit : binding Σ O (api_result unit E) := cleanup_binding (pure_binding (λ _,tt)) drop.

  Lemma ignore_none :
    drop_value_spec runtime hold release drop -∗
    consuming runtime hold scalar (discard reg) ignore_hit.
  Proof.
    iIntros "#Hdrop".
    iApply (consume_release runtime hold scalar (λ _,succeed tt) _ release drop with "[] Hdrop").
    iIntros "!>" (tmp w) "Htmp Hw". iExists w. by iFrame.
  Qed.

  (* A cache entry containing Python None is itself an owned lookup
     result. Its release precedes the audit, even if the release is a no-op. *)
  Definition route := dependent_binding (λ a : O * option O,
    match a.2 with
    | None => reindex_binding fetch fst
    | Some x =>
        if same reg x (none_value (module_ops reg))
        then reindex_binding (chain_binding ignore_hit
          (reindex_binding fetch (λ _ : unit,a.1))) (λ _,x)
        else reindex_binding reloaded (λ _,(a.1,x))
    end).

  Definition acquire_entry := result_entry (on_error_binding read drop) route.

  Theorem implement_acquire :
    loan_operation runtime hold maybe (find reg) read -∗
    inspect_spec -∗ fetch_spec -∗ drop_value_spec runtime hold release drop -∗
    success_loan runtime hold owned (obtain m) acquire_entry.
  Proof.
    iIntros "#Hread #Hinspect #Hfetch #Hdrop".
    iPoseProof (ignore_none with "Hdrop") as "#Hignore".
    iPoseProof (implement_reloaded with "Hinspect Hfetch") as "#Hreload".
    iApply (chain_success runtime hold (λ key hit, hold key ∗ maybe hit)%I
      (λ key,on_error release key (find reg key))
      (λ key hit,match hit with
        | None => load m key
        | Some x => if same reg x (none_value (module_ops reg))
          then chain (discard reg x) (λ _,load m key)
          else confirm_or_load m key x
        end) owned (on_error_binding read drop) route with "[] []").
    - by iApply (guard_loan with "Hread Hdrop").
    - iIntros "!>" ([key [x|]] w) "[Hkey Hx] Hw"; last by iApply ("Hfetch" with "Hkey Hw").
      rewrite /route /dependent_binding /=.
      destruct (same reg x (none_value (module_ops reg))).
      + iApply (run_chain runtime ignore_hit (reindex_binding fetch (λ _ : unit,key))
          x (discard reg x) (λ _,load m key) w (λ out _,success_refs scalar out)
          (λ out _,success_refs (owned key) out) with "(Hignore Hx Hw)").
        * by iIntros (err after _) "_".
        * iIntros ([] mid _) "_ Hw". by iApply ("Hfetch" with "Hkey Hw").
      + iApply ("Hreload" $! (key,x) w with "[Hkey Hx] Hw"). by iFrame.
  Qed.

  Lemma realize_acquire :
    realizable read -> realizable inspect -> realizable fetch ->
    realizable drop -> realizable acquire_entry.
  Proof.
    intros Hr Hi Hf Hd.
    have Hreload : realizable reloaded.
    { apply realize_result; first done. apply realize_reindex. by apply realize_retry. }
    have Hignore : realizable ignore_hit.
    { apply realize_cleanup; [apply realize_pure|done]. }
    apply realize_result; first by apply realize_on_error.
    intros [key [x|]] Φ; last exact (Hf key Φ).
    rewrite /route /dependent_binding /=. destruct (same reg x (none_value (module_ops reg))).
    - exact (realize_chain _ _ Hignore (realize_reindex _ (λ _ : unit,key) Hf) x Φ).
    - exact (Hreload (key,x) Φ).
  Qed.
End Acquire.
