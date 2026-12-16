From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram Objects Text Modules
  ImportCache CacheProgram CachePlain.
From SnakeEyes.Iris Require Import Contract Effects OperatorPhase Ownership Loan ResultLoan
  CacheTable CacheAssembly CacheRetirement LengthConversion Realization RegisteredReply
  RegisteredStorage RegisteredCache PrivateReply CountedTransition.

Section Plain.
  Context `{Countable Id, !objectsG Σ Id}.
  Context {S : Type} `{!ghost_varG Σ (S * option Id)}.
  Variable p : CacheProgram.program S Id.
  Variable chars : S -> Id -> option text.
  Variable γ : object_names.
  Variable pool : object_heap Id.
  Variable η : gname.
  Local Notation hold := (root γ).
  Local Notation state := (private_roots γ pool η).
  Local Notation m := (plain p chars).
  Local Notation services := (RegisteredCache.services p pool γ η).

  Lemma capture_plain :
    (∀ s, live pool (mapping p s)) -> ⊢
    capture_spec m state hold (capture p γ pool η).
  Proof.
    intros Hmap. iIntros "!>" (s) "Hw". iDestruct "Hw" as (rs) "Hw".
    iPoseProof (capture_ok p γ pool η Hmap $! (s,rs) with "Hw") as "H".
    iApply (run_wand with "H"). iIntros (d) "($ & $ & Hw)".
    iExists (rs ⊎ {[+ mapping p s +]}). iExact "Hw".
  Qed.

  Lemma read_plain route :
    ready pool id (query p route) ->
    ⊢ route_spec m state hold route (λ d key, related (query p route (d,key)))
      (RegisteredStorage.lookup p γ pool η route).
  Proof.
    intros Hready.
    iPoseProof (implement_private γ pool η (together hold hold) id (query p route) Hready)
      as "#Hread".
    iIntros "!>" (name s _) "Hd Hname Hw".
    iApply ("Hread" $! (mapping p s,name) s with "[Hd Hname] Hw"). by iFrame.
  Qed.

  Lemma drop_plain :
    ⊢ drop_value_spec state hold (release_value (module_ops m)) (drop p γ pool η).
  Proof.
    iIntros "!>" (x err s) "Hx Hw". iDestruct "Hw" as (rs) "Hw".
    iPoseProof (drop_ok p γ pool η $! x err (s,rs) with "Hx Hw") as "H".
    iApply (run_wand with "H"). iIntros (_) "H".
    iDestruct "H" as (after Hdrop) "Hw".
    change (after = released p x err (s,rs)) in Hdrop. subst after.
    iExists (dispose p x err s). iSplit; first done. iExists (rs ∖ {[+ x +]}). iExact "Hw".
  Qed.

  Lemma trim_plain : ⊢ trim_spec m state (trim_entry p γ pool η).
  Proof.
    iIntros "!>" (e s) "Hw". iDestruct "Hw" as (rs) "Hw".
    iPoseProof (trim_ok p γ pool η $! e (s,rs) with "Hw") as "H".
    iApply (run_wand with "H"). iIntros (_) "H".
    iDestruct "H" as (after Htrim) "Hw".
    change (after = trimmed p e (s,rs)) in Htrim. subst after.
    iExists (prune p e s). iSplit; first done. iExists rs. iExact "Hw".
  Qed.

  (* No new primitive implementation is assumed. The same counted
     graph bindings serve clients that hide their current ledger. *)
  Theorem supplied_plain :
    RegisteredCache.supported p pool -> ⊢ primitives m state hold services.
  Proof.
    intros (Hcap & Hdict & Hspec & Hflag & Htest & Hwait).
    iSplit; first by iApply (capture_plain Hcap).
    iSplit; first by iApply (read_plain true (Hdict true)).
    iSplit; first by iApply (read_plain false (Hdict false)).
    iSplit; first by iApply (implement_private γ pool η hold id _ Hspec).
    iSplit; first by iApply (implement_private γ pool η hold id _ Hflag).
    iSplit; first by iApply (implement_private γ pool η hold (λ _,None) _ Htest).
    iSplit; first by iApply (implement_private γ pool η hold Some _ Hwait).
    iSplit; [iApply drop_plain|iApply trim_plain].
  Qed.

  Definition entry := CacheAssembly.lookup m state services.

  Theorem implement_get :
    RegisteredCache.supported p pool ->
    ⊢ loan_operation state hold (accepted_ref hold) (get_module m) entry.
  Proof.
    intros Hok. iApply (CacheAssembly.implement_lookup m state hold services).
    iApply (supplied_plain Hok).
  Qed.

  Lemma realize_get : realizable entry.
  Proof. apply realize_lookup, realize_services. Qed.
End Plain.
