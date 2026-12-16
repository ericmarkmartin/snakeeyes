From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Modules Weakrefs ImportCache CacheBorrow.
From SnakeEyes.Iris Require Import Contract Effects Argument Methods LengthConversion
  OperatorPhase Consumption Loan ScalarLoan BorrowExport ImportCache Realization RealizeEffects.

Section Borrow.
  Context {Σ : gFunctors} {W O P E : Type}.
  Variable m : cache W O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation weak := (weak_ops m).
  Local Notation release := (release_value (module_ops m)).
  Local Notation optional := (accepted_ref hold).
  Local Notation use := (loan_operation runtime hold).
  Local Notation result := (api_result O E).

  Variable make : binding Σ O result.
  Variable inspect : binding Σ O (api_result (option O) E).
  Variable drop : binding Σ O unit.
  Variable refuse : binding Σ unit result.
  Local Notation drop_spec := (drop_value_spec runtime hold release drop).
  Definition make_spec := use hold (λ x, make_weak weak WeakRef x None) make.
  Definition inspect_spec := use optional (read_weak weak AcquireTarget) inspect.
  Definition refuse_spec := consuming runtime scalar scalar
    (λ _ : unit, reject (unretained m)) refuse.

  Definition check_link := chain_binding (cleanup_binding make drop)
    (cleanup_binding inspect drop).
  Definition return_target := optional_binding (cleanup_binding (pure_binding id) drop) refuse.
  Definition borrow := chain_binding check_link return_target.

  (* Creating the weak reference consumes the module's first strong
     occurrence on either exit. Inspecting a live target obtains a
     fresh strong occurrence before releasing the weak reference. *)
  Lemma implement_attempt :
    make_spec -∗ inspect_spec -∗ drop_spec -∗
    consuming runtime hold optional (attempt m) check_link.
  Proof.
    iIntros "Hmake Hread #Hdrop".
    iApply (sequence_consumers runtime hold hold optional _ _ _ _ with "[Hmake] [Hread]").
    - by iApply (consume_release with "Hmake Hdrop").
    - by iApply (consume_release with "Hread Hdrop").
  Qed.

  Lemma implement_return :
    drop_spec -∗ refuse_spec -∗ consuming runtime optional scalar (finish m) return_target.
  Proof.
    iIntros "#Hdrop #Hfail !>" ([x|] w) "Hx Hw".
    - iPoseProof (consume_release runtime hold scalar succeed (pure_binding id)
        release drop with "[] Hdrop") as "#Huse".
      { iIntros "!>" (obj u) "Ho Hu". iExists u. by iFrame. }
      by iApply ("Huse" $! x w with "Hx Hw").
    - by iApply ("Hfail" $! tt w with "Hx Hw").
  Qed.

  (* Only the logical identity is returned. The final occurrence is
     consumed before the caller gets any representation of the borrow. *)
  Theorem implement_borrow :
    tracks m -> make_spec -∗ inspect_spec -∗ drop_spec -∗ refuse_spec -∗
    consuming runtime hold scalar (borrow_module m) borrow.
  Proof.
    intros Htrack. iIntros "#Hmake #Hread #Hdrop #Hfail".
    iPoseProof (sequence_consumers runtime hold optional scalar check_link return_target
      (attempt m) (finish m) with "[] []") as "#Huse".
    { by iApply (implement_attempt with "Hmake Hread Hdrop"). }
    { by iApply (implement_return with "Hdrop Hfail"). }
    iIntros "!>" (x w) "Hx Hw".
    iApply (run_wand borrow with "(Huse Hx Hw)"). iIntros (out) "H".
    iDestruct "H" as (after Hfinish) "[Hout Hw]". iExists after.
    iFrame. iPureIntro. by apply finish_exact.
  Qed.

  Lemma realize_borrow :
    realizable make -> realizable inspect -> realizable drop -> realizable refuse ->
    realizable borrow.
  Proof.
    intros Hmake Hread Hdrop Hfail. apply realize_chain.
    - apply realize_chain; by apply realize_cleanup.
    - intros [x|] Φ; last exact (Hfail tt Φ).
      exact (realize_cleanup (pure_binding id) drop (realize_pure _) Hdrop x Φ).
  Qed.

  Variable strong : binding Σ O result.
  Definition add := chain_binding strong borrow.

  Theorem implement_add :
    tracks m -> use hold (add_ref m) strong -∗ make_spec -∗ inspect_spec -∗
    drop_spec -∗ refuse_spec -∗ use scalar (add_module m) add.
  Proof.
    iIntros (Htrack) "Hnew Hmake Hread Hdrop Hfail".
    iApply (chain_consumer with "Hnew").
    by iApply (implement_borrow Htrack with "Hmake Hread Hdrop Hfail").
  Qed.

  Lemma realize_add :
    realizable strong -> realizable make -> realizable inspect -> realizable drop ->
    realizable refuse -> realizable add.
  Proof.
    intros Hnew Hmake Hread Hdrop Hfail. apply realize_chain; first done. by apply realize_borrow.
  Qed.

  Context {Handle Value : Type}.
  Variable receiver : Handle -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable denotes : Value -> option Handle -> Prop.
  Variable address : W -> O -> Handle.
  Variable resolve : binding Σ Handle O.
  Variable publish : binding Σ result Value.

  Theorem export_add :
    tracks m -> retained m live ->
    loan_spec runtime receiver hold resolve -∗
    borrow_publisher runtime live denotes address publish -∗
    use hold (add_ref m) strong -∗ make_spec -∗ inspect_spec -∗
    drop_spec -∗ refuse_spec -∗
    add_spec m runtime receiver denotes live address (borrowed_entry resolve add publish).
  Proof.
    iIntros (Htrack Hsafe) "Hrecv Hpub Hnew Hmake Hread Hdrop Hfail".
    iApply (publish_borrow runtime receiver hold live denotes address (add_module m)
      resolve add publish with "Hrecv [Hnew Hmake Hread Hdrop Hfail] Hpub").
    - intros x w obj after. by apply valid_add.
    - by iApply (implement_add Htrack with "Hnew Hmake Hread Hdrop Hfail").
  Qed.
End Borrow.
