From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Audit.
From SnakeEyes.Iris Require Import Contract Effects Bind Methods OperatorPhase LengthConversion
  Loop GuardedLoop AuditHook.

(* A successfully called hook is released before asking the iterator
   for another one. A failing hook is still rooted when the loop exits.
   Its release must wait for tracing to resume. *)
Section Interpreter.
  Context {Σ : gFunctors} {W O C E : Type}.
  Variable m : audit_model W O C E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold cursor : O -> iProp Σ.
  Local Notation status := (api_result unit E).
  Local Notation item := (api_result (option O) E).
  Local Notation tail := (status * option O)%type.
  Variable next : binding Σ O item.
  Variable one : binding Σ (O * O * O) status.
  Variable drop : binding Σ O unit.
  Variable switch : binding Σ tracing unit.
  Local Notation release_spec := (drop_value_spec runtime hold (release m) drop).
  Local Notation ref := (accepted_ref hold).

  Definition advance_spec :=
    (□ ∀ it w, hold it -∗ cursor it -∗ runtime w None -∗
      run_effect runtime next it (advance m it) w
        (λ out _, hold it ∗ cursor it ∗ success_refs ref out))%I.

  Definition step name args it : program Σ (unit + tail) :=
    Bind.invoke next it (λ x, match x with
      | Raised e => finish (inr (Raised e,None))
      | Returned None => finish (inr (Returned tt,None))
      | Returned (Some h) => Bind.invoke one (h,name,args) (λ out,
          match out with
          | Raised e => finish (inr (Raised e,Some h))
          | Returned _ => Bind.invoke drop h (λ _, finish (inl tt))
          end)
      end).

  Definition roots name args it := (hold name ∗ hold args ∗ hold it ∗ cursor it)%I.
  Definition pre name args it (_ : unit) w := (roots name args it ∗ runtime w None)%I.
  Definition post name args it (_ : unit) w (r : tail) :=
    (∃ final, ⌜python m name args it w r.1 r.2 final⌝ ∗ roots name args it ∗
      ref r.2 ∗ runtime final (pending r.1))%I.

  Lemma iteration name args it :
    advance_spec -∗ AuditHook.spec m runtime hold one -∗ release_spec -∗
    loop_step (step name args it) (pre name args it) (post name args it).
  Proof.
    iIntros "#Hnext #Hone #Hdrop !>" ([] w) "[(Hn & Ha & Hi & Hc) Hw]".
    iApply (run_wand with "(Hnext Hi Hc Hw)"). iIntros (x) "H".
    iDestruct "H" as (mid Hnext) "[(Hi & Hc & Hx) Hw]". destruct x as [[h|]|e].
    - iApply (run_wand with "(Hone Hx Hn Ha Hw)"). iIntros (out) "H".
      iDestruct "H" as (done Hcall) "[(Hh & Hn & Ha) Hw]". destruct out as [[]|e].
      + iApply (run_wand with "(Hdrop Hh Hw)"). iIntros (_) "H".
        iDestruct "H" as (after Hdrop) "Hw". iExists after.
        iSplitL; first by iFrame.
        iIntros ([out held]) "H". iDestruct "H" as (final Htail) "H".
        iExists final. iFrame. iPureIntro. eapply Continue; eauto.
      + iExists done. iFrame. iPureIntro. eapply HookFailed; eauto.
    - iExists mid. iFrame. iPureIntro. by apply Exhausted.
    - iExists mid. iFrame. iPureIntro. by apply NextFailed.
  Qed.

  Definition body name args it := guarded (step name args it).
  Definition finish_trace (r : tail) :=
    Bind.invoke switch Resume (λ _,
      match r.2 with
      | Some h => Bind.invoke drop h (λ _, finish r.1)
      | None => finish r.1
      end).
  Definition execute name args it := Bind.invoke switch Suppress (λ _,
    Bind.invoke (body name args it) tt finish_trace).
  Definition entry : binding Σ (O * O * O) status :=
    dispatch (λ a, execute a.1.1 a.1.2 a.2).

  Definition spec (loop : binding Σ (O * O * O) status) :=
    (□ ∀ name args it w, roots name args it -∗ runtime w None -∗
      run_effect runtime loop (name,args,it) (traced m name args it) w
        (λ _ _, roots name args it))%I.

  Theorem install :
    advance_spec -∗ AuditHook.spec m runtime hold one -∗ release_spec -∗
    switch_spec m runtime switch -∗ spec entry.
  Proof.
    iIntros "#Hnext #Hone #Hdrop #Hswitch !>" (name args it w) "Hr Hw".
    iPoseProof (iteration name args it with "Hnext Hone Hdrop") as "#Hstep".
    iPoseProof (implement_loop _ _ _ (body name args it) with "[] Hstep") as "#Hloop".
    { iApply GuardedLoop.fold. }
    iApply (run_wand with "(Hswitch Hw)"). iIntros (_) "H".
    iDestruct "H" as (start Hsuppress) "Hw".
    iApply (run_wand with "(Hloop [$Hr $Hw])"). iIntros ([out held]) "H".
    iDestruct "H" as (done Hrun) "(Hr & Hheld & Hw)".
    iApply (run_wand with "(Hswitch Hw)"). iIntros (_) "H".
    iDestruct "H" as (resumed Hresume) "Hw". destruct held as [h|].
    - iApply (run_wand with "(Hdrop Hheld Hw)"). iIntros (_) "H".
      iDestruct "H" as (final Hdrop) "Hw". iExists final. iFrame.
      iPureIntro. by exists start,(Some h),done,resumed.
    - iExists resumed. iFrame. iPureIntro. by exists start,None,done,resumed.
  Qed.
End Interpreter.
