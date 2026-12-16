From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects CacheProgram FailureLedger
  ModuleRemoval RemovalProgram.
From SnakeEyes.Iris Require Import Contract Loan ScalarLoan ExceptionFilter OnFailure
  Ownership CountedTransition CountedRecovery RegisteredReply ModuleRemoval StorageRead Realization.

Section Removal.
  Context {S : Type} `{Countable Id}.
  Variable p : CacheProgram.program S Id.
  Variable c : callbacks S Id.
  Variable pool : object_heap Id.
  Local Notation test := (is_missing c).
  Local Notation merge := (chain_error c).
  Local Notation none := (λ _ : unit,@None Id).
  Local Notation act b := (call p c b).
  Local Notation q := (RemovalProgram.counted p c).

  Definition supported :=
    (∀ b,ready pool none (act b)) ∧ safe pool merge.

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation current := (registered γ pool η).
  Local Notation hold := (root γ).
  Local Notation store := (CountedTransition.counted γ pool η).
  Local Notation op b := (answer γ pool η none (act b)).

  Definition inspect := storage_read current (λ _ e,Some (test e)).
  Definition dismiss_step e s (_ : option Id) := (tt,dismiss c e s,@None Id).
  Definition clear := counted_step γ pool η dismiss_step (λ _,None) (λ _,None).
  Definition delete := entry q current (op true) (op false) inspect clear.
  Definition handler := recover γ pool η merge delete.

  Lemma test_ok : ⊢ exception_test_spec current test inspect.
  Proof.
    iIntros "!>" (e w) "Hw".
    iApply (run_storage_read current (λ _ e,Some (test e)) w (Some e)
      e (test e) _ eq_refl with "Hw"). by iIntros "$".
  Qed.

  Lemma clear_ok :
    ⊢ exception_clear_spec current test (ModuleRemoval.clear q) clear.
  Proof.
    iIntros "!>" (e [s rs] _) "Hw".
    iApply (run_counted γ pool η dismiss_step (λ _,None) (λ _,None)
      e s rs (Some e) _ with "Hw []"); [done|done|done|].
    iIntros "Hw _". iExists (dismiss c e s,rs). by iFrame.
  Qed.

  Theorem delete_ok :
    supported -> ⊢ loan_operation current hold scalar (ModuleRemoval.delete q) delete.
  Proof.
    intros [Hops _]. iApply (ModuleRemoval.implement q current hold
      (op true) (op false) inspect clear).
    - iApply (implement_reply γ pool η none (act true) hold (Hops true)).
    - iApply (implement_reply γ pool η none (act false) hold (Hops false)).
    - iApply test_ok.
    - iApply clear_ok.
  Qed.

  Theorem implement :
    supported -> ⊢ handler_spec current hold (RemovalProgram.handler p c) handler.
  Proof.
    intros Hsafe.
    iApply (CountedRecovery.implement γ pool η merge hold (ModuleRemoval.delete q)
      delete (proj2 Hsafe)). iApply (delete_ok Hsafe).
  Qed.

  Lemma realize_delete : realizable delete.
  Proof.
    apply ModuleRemoval.realize;
      [apply realize_answer|apply realize_answer|apply realize_storage_read|apply realize_counted].
  Qed.

  Lemma realize : realizable handler.
  Proof. apply CountedRecovery.realize, realize_delete. Qed.

  Theorem execute key old s rs e t :
    supported -> RemovalProgram.recover p c key old s = (e,t) ->
    hold key -∗ store s rs (Some old) ==∗ hold key ∗ store t rs (Some e).
  Proof.
    iIntros (Hsafe Hresult) "Hkey Hw".
    iPoseProof (implement Hsafe $! key old (s,rs) with "Hkey Hw") as "H".
    iMod (realize (key,old) _ with "H") as (other) "H".
    iDestruct "H" as ([u us] Hstep) "H".
    apply (track_handler p c key old s rs other u us) in Hstep as [Hplain ->].
    apply (recover_ok p c key old s other u) in Hplain.
    rewrite /EffectProgram.reported Hresult in Hplain.
    destruct Hplain as [-> ->]. by iFrame.
  Qed.
End Removal.
