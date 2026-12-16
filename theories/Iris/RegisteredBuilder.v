From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Modules ImportCache
  CacheProgram CacheBuilder.
From SnakeEyes.Iris Require Import Contract Effects EffectConsequence OperatorPhase
  Ownership Loan ResultLoan ScalarLoan LengthConversion RegisteredReply RegisteredStorage
  CountedTransition CacheTable CacheCreate CacheInsert Realization.

Section Builder.
  Context `{Countable Id} {S : Type}.
  Variable b : builder S Id.
  Variable d : Id.
  Variable pool : object_heap Id.
  Local Notation p := (callbacks b).
  Local Notation m := (insertion b).
  Local Notation W := (world S Id).

  (* The interpreter holds the same mapping across callbacks. The
     callback state and the mapping contents may still change. *)
  Definition supported :=
    (∀ s, mapping p s = d) ∧
    (∀ direct, ready pool id (query p direct)) ∧
    ready pool Some (allocate b) ∧ initializes b ∧
    ready pool (λ _,None) (CacheBuilder.assign b).

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation hold := (root γ).
  Local Notation inner := (registered γ pool η).
  Local Notation outer := (pinned inner hold d).
  Local Notation respond := (answer γ pool η).
  Local Notation release := (drop p γ pool η).
  Local Notation read exact := (respond id (query p exact)).
  Local Notation create := (respond Some (allocate b)).
  Local Notation write := (respond (λ _,None) (CacheBuilder.assign b)).

  (* Use a callback reply to realize a stronger operation when its
     post-state justifies every additional semantic fact. *)
  Lemma certify {A B : Type} (borrow : A -> iProp Σ) (item : B -> option Id)
      (call : A -> S -> api_result B Id * S) (action : A -> effect W B Id) :
    ready pool item call ->
    (∀ a w r last, observe item call (λ _,None) a w r last -> action a w r last) ->
    ⊢ loan_operation inner borrow (λ x, accepted_ref hold (item x)) action (respond item call).
  Proof.
    intros Hready Hok. iIntros "!>" (a w) "Ha Hw".
    iPoseProof (implement_reply γ pool η item call borrow Hready with "Ha Hw") as "H".
    iApply (run_effect_weaken with "H"). apply Hok.
  Qed.

  Lemma read_ok exact :
    ready pool id (query p exact) ->
    ⊢ route_spec m inner hold exact (λ table name, query_result b exact (table,name)) (read exact).
  Proof.
    intros Hready. iIntros "!>" (name w _) "Hd Hkey Hw".
    iApply (run_effect_frame with "[Hd Hkey]"); first by iFrame.
    by iApply (run_answer γ pool η id (query p exact) (λ _,None)
      (table m w,name) w (Hready _ w.1) with "Hw").
  Qed.

  Lemma create_ok :
    ready pool Some (allocate b) -> initializes b ->
    ⊢ fresh_spec m inner hold create.
  Proof.
    intros Hready Hinit.
    apply (certify hold Some (allocate b) (new_named (ops b)) Hready).
    intros name w out after. by apply construct_exact.
  Qed.

  Lemma write_ok :
    ready pool (λ _,None) (CacheBuilder.assign b) -> ⊢ write_spec m inner hold write.
  Proof.
    intros Hready.
    apply (certify (together (together hold hold) hold) (λ _,None) (CacheBuilder.assign b)
      (λ p, CacheCreate.assign m p.1 p.2) Hready).
    intros [[table name] obj] w out after. by apply assign_exact.
  Qed.

  Definition strong := insert_entry m inner (fixed d) (read true) (read false)
    create write release.

  Theorem implement_strong :
    supported -> ⊢ loan_operation outer hold hold (add_ref m) strong.
  Proof.
    intros (Htable & Hread & Hnew & Hinit & Hwrite).
    iApply (implement_insert m inner hold outer (fixed d) (read true) (read false)
      create write release).
    iSplit; first by iApply (lend_fixed m inner hold d (λ w, Htable w.1)).
    iSplit; first by iApply (read_ok true (Hread true)).
    iSplit; first by iApply (read_ok false (Hread false)).
    iSplit; first by iApply (create_ok Hnew Hinit).
    iSplit; [iApply (write_ok Hwrite)|iApply (drop_ok p γ pool η)].
  Qed.

  Lemma realize_strong : realizable strong.
  Proof.
    apply realize_insert; first apply realize_fixed.
    all: first [apply realize_answer|apply realize_counted].
  Qed.
End Builder.
