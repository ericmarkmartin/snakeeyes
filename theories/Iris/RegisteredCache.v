From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects ImportCache CacheProgram CacheProfile.
From SnakeEyes.Iris Require Import Contract OperatorPhase Ownership Loan CacheTable
  CacheAssembly CacheClassifier OptionalExport OptionalPublication RegisteredReply
  RegisteredStorage CountedTransition ImportCache.

Section Registered.
  Context `{Countable Id} {S : Type}.
  Variable p : program S Id.
  Variable pool : object_heap Id.
  Local Notation W := (world S Id).
  Local Notation m := (profile p).

  (* Deterministic callbacks can issue an existing identity or raise
     an existing exception. No freshness or disjointness is required. *)
  Definition supported :=
    (∀ s, live pool (mapping p s)) ∧
    (∀ b, ready pool id (query p b)) ∧
    ready pool id (attribute p (spec_name p)) ∧
    ready pool id (attribute p (flag_name p)) ∧
    ready pool (λ _,None) (evaluate p) ∧
    ready pool Some (invoke p).

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation hold := (root γ).
  Local Notation current := (registered γ pool η).
  Local Notation during := (opened p γ pool η).
  Local Notation respond := (answer γ pool η).

  Definition services : operations Σ Id Id := {|
    retain_mapping := capture p γ pool η;
    in_dict := RegisteredStorage.lookup p γ pool η true;
    in_mapping := RegisteredStorage.lookup p γ pool η false;
    get_spec_field := respond id (attribute p (spec_name p));
    get_flag_field := respond id (attribute p (flag_name p));
    test_flag := respond (λ _,None) (evaluate p);
    call_waiter := respond Some (invoke p);
    release_ref := drop p γ pool η;
    trim_frames := trim_entry p γ pool η
  |}.

  Theorem supplied :
    supported -> ⊢ open_primitives m during hold services current.
  Proof.
    intros (Ht & Hq & Hs & Hf & Hb & Hw).
    iSplit; first by iApply (capture_ok p γ pool η Ht).
    iSplit; first by iApply (route_ok p γ pool η true (Hq true)).
    iSplit; first by iApply (route_ok p γ pool η false (Hq false)).
    iSplit; first by iApply (implement_reply γ pool η _ _ hold Hs).
    iSplit; first by iApply (implement_reply γ pool η _ _ hold Hf).
    iSplit; first by iApply (implement_reply γ pool η _ _ hold Hb).
    iSplit; first by iApply (implement_reply γ pool η _ _ hold Hw).
    iSplit; [iApply (drop_ok p γ pool η)|iApply (trim_ok p γ pool η)].
  Qed.

  Lemma realize_services : realizable_operations services.
  Proof.
    unfold realizable_operations.
    repeat apply conj; first [apply realize_answer | apply realize_counted].
  Qed.

  Theorem implement_lookup :
    supported -> ⊢ loan_operation current hold (accepted_ref hold)
      (get_module m) (CacheAssembly.lookup m during services).
  Proof.
    intros Hok. iApply (implement_open m during hold services current). iApply (supplied Hok).
  Qed.

  Lemma export {Handle Value} receive owns denotes
      (resolve : binding Σ Handle Id)
      (publish : binding Σ (api_result (option Id) Id) Value) :
    supported -> loan_spec current receive hold resolve -∗
    optional_publication_spec current hold denotes owns publish -∗
    get_spec m current receive owns denotes
      (CacheAssembly.get m during services resolve publish).
  Proof.
    iIntros (Hok) "Hresolve Hpub".
    iApply (publish_optional_loan current receive hold hold denotes owns
      (get_module m) resolve (CacheAssembly.lookup m during services) publish
      with "Hresolve [] Hpub").
    iApply (implement_lookup Hok).
  Qed.

  Theorem classify x w :
    supported -> hold x -∗ current w None ==∗
      ∃ z, open_result m hold current x w z.
  Proof.
    iIntros (Hok) "Hx Hw".
    iApply (execute_open m during hold services current x w realize_services with "[] Hx Hw").
    iApply (supplied Hok).
  Qed.
End Registered.
