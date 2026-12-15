From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result ContextManager ExceptionStack.
From SnakeEyes.Iris Require Import Contract ContextManager ContextRealization.

Definition exit_stack {A E} s (r : api_result A E) :=
  match r with Returned _ => s | Raised e => push_frame (Some e) s end.

(* A normal exit runs in the existing handler frame. A failing body
   suspends that frame and lends the new handler to both callbacks.
   Its private ticket stays outside their reach until restoration. *)
Section Scope.
  Context {Σ : gFunctors} {W Slot E A : Type} `{Countable Id}.
  Variable model : context_model W Id Slot E.
  Variable state : handler_stack E -> W -> option E -> iProp Σ.
  Variable ticket : handler_stack E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable s : handler_stack E.
  Local Notation runtime := (state s).
  Local Notation active := (λ e, state (push_frame (Some e) s)).
  Local Notation reason := (api_result A E).
  Local Notation result := (api_result Id E).
  Local Notation verdict := (api_result bool E).

  Variable discard : binding Σ Id unit.
  Variable call_exit : binding Σ (Id * reason) result.
  Variable test : binding Σ (E * Id) verdict.
  Variable finish : binding Σ (Id * E * verdict) unit.

  Definition suspended (r : reason) : iProp Σ :=
    match r with Returned _ => emp%I | Raised _ => ticket s end.

  Definition scoped_exit_spec : iProp Σ :=
    (□ ∀ saved r w, hold saved -∗ runtime w (pending_error r) -∗
      run call_exit (saved,r) (λ reply, ∃ mid,
        ⌜invoke_exit model saved (exit_args model w r) w reply mid⌝ ∗
        hold saved ∗ returned_ref hold reply ∗ suspended r ∗
        state (exit_stack s r) mid (pending_error reply)))%I.

  Definition scoped_test_spec : iProp Σ :=
    (□ ∀ e obj w, hold obj -∗ active e w None -∗ run test (e,obj) (λ answer,
      ∃ next, ⌜test_exit_result model e obj w answer next⌝ ∗
        active e next (pending_error answer)))%I.

  Definition scoped_finish_spec : iProp Σ :=
    (□ ∀ saved e answer w, hold saved -∗ ticket s -∗ active e w (pending_error answer) -∗
      run finish (saved,e,answer) (λ _, ∃ after,
        let pending := pending_error (@resolve_exception A E e answer) in
        ⌜finish_handling model saved e pending w after⌝ ∗ runtime after pending))%I.

  Variable carry : A -> iProp Σ.

  Lemma implement_scoped_leave :
    scoped_exit_spec -∗ scoped_test_spec -∗ scoped_finish_spec -∗
    discard_spec model runtime hold discard -∗
    leave_spec model runtime hold carry (leave_binding discard call_exit test finish).
  Proof.
    iIntros "#Hexit #Htest #Hfinish #Hdrop !>" (saved r w) "Hsaved Hcarry Hw".
    iApply (run_wand call_exit with "(Hexit Hsaved Hw)"). iIntros (reply) "Hr".
    iDestruct "Hr" as (mid Hexit) "(Hsaved & Hreply & Hticket & Hw)".
    destruct r as [a|e], reply as [obj|replacement].
    - iApply (run_wand discard with "(Hdrop Hsaved Hw)"). iIntros (_) "H".
      iDestruct "H" as (cleanup Hdrop) "Hw".
      iApply (run_wand discard with "(Hdrop Hreply Hw)"). iIntros (_) "H".
      iDestruct "H" as (after Hobj) "Hw". iExists after. iFrame.
      iPureIntro. exists (Returned obj), mid. split; first done. split; first done. by exists cleanup.
    - iApply (run_wand discard with "(Hdrop Hsaved Hw)"). iIntros (_) "H".
      iDestruct "H" as (after Hdrop) "Hw". iExists after. iFrame.
      iPureIntro. exists (Raised replacement), mid. simpl. auto.
    - iPoseProof ("Htest" $! e obj mid with "Hreply Hw") as "H".
      iApply (run_wand test with "H"). iIntros (answer) "H".
      iDestruct "H" as (ready Htest) "Hw".
      iPoseProof ("Hfinish" $! saved e answer ready with "Hsaved Hticket Hw") as "H".
      iApply (run_wand finish with "H"). iIntros (_) "H".
      iDestruct "H" as (after Hfinal) "Hw". iExists after. iFrame "Hw".
      iSplit; last by destruct answer as [[]|].
      iPureIntro. exists (Returned obj), mid. split; first done. by exists answer, ready.
    - iPoseProof ("Hfinish" $! saved e (Raised replacement) mid with "Hsaved Hticket Hw") as "H".
      iApply (run_wand finish with "H"). iIntros (_) "H".
      iDestruct "H" as (after Hfinal) "Hw". iExists after. iFrame.
      iPureIntro. exists (Raised replacement), mid. simpl. auto.
  Qed.

  Variable lookup : binding Σ (manager_method * Id) result.
  Variable enter : binding Σ Id result.
  Variable body : Id -> W -> reason -> W -> Prop.
  Variable execute : binding Σ Id reason.

  Lemma implement_scoped_manager :
    method_spec model runtime hold lookup -∗ discard_spec model runtime hold discard -∗
    invoke_enter_spec model runtime hold enter -∗ body_spec runtime hold body carry execute -∗
    scoped_exit_spec -∗ scoped_test_spec -∗ scoped_finish_spec -∗
    context_spec model runtime hold body carry
      (manager_entry discard lookup enter execute call_exit test finish).
  Proof.
    iIntros "#Hlookup #Hdrop #Henter #Hbody #Hexit #Htest #Hfinish".
    iApply (implement_context with "[] Hbody []").
    - iApply (implement_enter with "[] Henter Hdrop").
      iApply (implement_capture with "Hlookup Hdrop").
    - iApply (implement_scoped_leave with "Hexit Htest Hfinish Hdrop").
  Qed.
End Scope.
