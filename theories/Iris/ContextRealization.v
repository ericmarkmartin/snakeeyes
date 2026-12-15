From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result ContextManager.
From SnakeEyes.Iris Require Import Contract ContextManager Realization.

(* Realization follows the same control flow as the proof rules.
   A failed setup never runs the body. A normal body never converts
   the result of the exit method to a Boolean. *)
Section Composition.
  Context {Σ : gFunctors} {Id E A : Type}.
  Local Notation result := (api_result Id E).
  Local Notation pair := (api_result (Id * Id) E).
  Local Notation reason := (api_result A E).
  Local Notation outcome := (api_result (completion A) E).
  Variable discard : binding Σ Id unit.
  Variable lookup : binding Σ (manager_method * Id) result.
  Variable enter : binding Σ Id result.
  Variable execute : binding Σ Id reason.
  Variable call_exit : binding Σ (Id * reason) result.
  Variable test : binding Σ (E * Id) (api_result bool E).
  Variable finish : binding Σ (Id * E * api_result bool E) unit.

  Lemma realize_capture :
    realizable discard -> realizable lookup -> realizable (capture_binding discard lookup).
  Proof.
    iIntros (Hd Hl x Φ) "H".
    iMod (Hl (EnterMethod,x) _ with "H") as ([f|e]) "H"; last first.
    { iMod (Hd x _ with "H") as (_) "H". by iExists (Raised e). }
    iMod (Hl (ExitMethod,x) _ with "H") as ([g|e]) "H".
    - iMod (Hd x _ with "H") as (_) "H". by iExists (Returned (f,g)).
    - iMod (Hd f _ with "H") as (_) "H".
      iMod (Hd x _ with "H") as (_) "H". by iExists (Raised e).
  Qed.

  Lemma realize_enter (capture : binding Σ Id pair) :
    realizable capture -> realizable enter -> realizable discard ->
    realizable (enter_binding capture enter discard).
  Proof.
    iIntros (Hc He Hd x Φ) "H".
    iMod (Hc x _ with "H") as ([[f g]|e]) "H"; last by iExists (Raised e).
    iMod (He f _ with "H") as ([y|e]) "H"; first by iExists (Returned (g,y)).
    iMod (Hd g _ with "H") as (_) "H". by iExists (Raised e).
  Qed.

  Lemma realize_leave :
    realizable discard -> realizable call_exit -> realizable test -> realizable finish ->
    realizable (leave_binding discard call_exit test finish).
  Proof.
    iIntros (Hd Hx Ht Hf [saved r] Φ) "H".
    iMod (Hx (saved,r) _ with "H") as (reply) "H".
    destruct r as [a|e], reply as [y|r].
    - iMod (Hd saved _ with "H") as (_) "H". iMod (Hd y _ with "H") as (_) "H".
      by iExists (Returned (Completed a)).
    - iMod (Hd saved _ with "H") as (_) "H". by iExists (Raised r).
    - iMod (Ht (e,y) _ with "H") as (v) "H".
      iMod (Hf (saved,e,v) _ with "H") as (_) "H". by iExists (resolve_exception e v).
    - iMod (Hf (saved,e,Raised r) _ with "H") as (_) "H". by iExists (Raised r).
  Qed.

  Lemma realize_context (start : binding Σ Id pair) (leave : binding Σ (Id * reason) outcome) :
    realizable start -> realizable execute -> realizable leave ->
    realizable (context_binding start execute leave).
  Proof.
    iIntros (Hs Hb Hl x Φ) "H".
    iMod (Hs x _ with "H") as ([[saved y]|e]) "H"; last by iExists (Raised e).
    iMod (Hb y _ with "H") as (r) "H". by iApply (Hl (saved,r)).
  Qed.

  Definition manager_entry :=
    context_binding (enter_binding (capture_binding discard lookup) enter discard)
      execute (leave_binding discard call_exit test finish).

  Lemma realize_manager :
    realizable discard -> realizable lookup -> realizable enter -> realizable execute ->
    realizable call_exit -> realizable test -> realizable finish -> realizable manager_entry.
  Proof.
    intros Hd Hl He Hb Hx Ht Hf. apply realize_context.
    - apply realize_enter; [by apply realize_capture|done|done].
    - exact Hb.
    - by apply realize_leave.
  Qed.
End Composition.
