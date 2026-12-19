From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Errors ExceptionFields ContextEdge.
From SnakeEyes.Iris Require Import Contract Ownership StorageRead CountedTransition
  RegisteredContext Loan Bind Realization RealizeBind.
Require SnakeEyes.Iris.ExceptionSlot SnakeEyes.Iris.TraceAssignment.

(* One diagnostic implementation for exceptions already in the heap.
   The chosen object can depend on the world and on the attempted
   deletion or bad value. This implementation leaves the edge alone. *)
Section Diagnostic.
  Context {W : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable site : context_site Id.
  Variable m : field_model W Id Id.
  Variable error : trace_error -> W -> Id * W.
  Local Notation slot := (ExceptionSlot.value site m Trace).
  Local Notation state := (storage γ η site slot).

  Definition choose w (why : trace_error) := Some (slot w,why).
  Definition inspect := storage_read (λ w rs,state w rs None) choose.
  Definition issue why w (_ : option Id) :=
    let r := error why w in (Raised (Value:=unit) r.1,r.2,Some r.1).
  Definition install v := counted_step γ (heap site v) η issue (λ _,None) (λ _,None).
  Definition raise := loan_binding inspect
    (dispatch (λ p : option Id * trace_error,invoke (install p.1) p.2 finish)).

  Lemma realize : realizable raise.
  Proof.
    apply realize_loan; first apply realize_storage_read.
    apply realize_dispatch; intros p.
    apply realize_invoke; first apply realize_counted. intros. apply realize_finish.
  Qed.

  Definition allowed := ∀ why w,let r := error why w in
    live (heap site (slot w)) r.1 ∧ slot r.2 = slot w ∧ bad_trace m why w r.1 r.2.

  Theorem implements :
    allowed -> ⊢ TraceAssignment.diagnostic γ η site m raise.
  Proof.
    intros Hok. iIntros "!>" (why w rs) "Hw".
    iApply (run_storage_read _ choose w rs why (slot w,why) _ eq_refl with "Hw").
    iIntros "[Hw Hd]". destruct (Hok why w) as (Hlive & Hslot & Hbad).
    iApply (run_counted γ (heap site (slot w)) η issue (λ _,None) (λ _,None)
      why w rs None _ Hlive with "Hw []"); [done|done|].
    iIntros "Hw _". iExists (error why w).1,(error why w).2. iSplit; first done.
    rewrite /storage Hslot. by iFrame.
  Qed.
End Diagnostic.
