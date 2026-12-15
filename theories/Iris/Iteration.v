From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Protocol Iteration.
From SnakeEyes.Iris Require Import Contract Reference.

Section Iteration.
  Context {Σ : gFunctors} {W O H V Slot E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owns : H -> O -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable capabilities : W -> O -> capability -> bool.
  Variable lookup : iteration_kind -> W -> O -> option Slot.
  Variable invoke : iteration_kind -> iter_route Slot -> O -> W -> api_result O E -> W -> Prop.

  Definition generic_get_iter_spec kind (entry : binding Σ H (api_result O E)) : iProp Σ :=
    unary_spec runtime receiver (get_iter_call capabilities lookup invoke kind) entry.

  Lemma run_get_iter kind entry p x w :
    generic_get_iter_spec kind entry -∗ receiver p x -∗ runtime w None -∗
    run entry p (λ out, receiver p x ∗ ∃ after,
       ⌜match out with
        | Returned iter => supports (iter_check kind) (capabilities after iter) = true
        | Raised _ => True end⌝ ∗ runtime after (pending_error out))%I.
  Proof.
    iIntros "Hapi Hp Hw". iApply (run_unary with "Hapi Hp Hw").
    iIntros (out after Hcall) "Hp Hw". iFrame "Hp". iExists after. iFrame.
    iPureIntro. destruct Hcall as [_ Hout]. destruct out; tauto.
  Qed.

  (* Self-iteration preserves the handle itself and transfers a separate
     ownership obligation for the same object. *)
  Definition generic_self_iter_spec (entry : binding Σ H V) : iProp Σ :=
    (□ ∀ p x w, receiver p x -∗ runtime w None -∗
      run entry p (λ v, ⌜denotes v (Some p)⌝ ∗ receiver p x ∗ owns p x ∗ runtime w None))%I.

  Variable advance : O -> W -> api_result (option O) E -> W -> Prop.
  Variable is_stop : E -> bool.
  Variable release_stop : E -> W -> W -> Prop.

  (* Exhaustion and failure both return an absent value. The logical
     outcome retains their different exception effects. *)
  Definition next_item (out : api_result (option O) E) :=
    match out with Returned item => item | Raised _ => None end.

  Definition generic_next_post p x w v : iProp Σ :=
    (receiver p x ∗ ∃ out after,
       ⌜next_call advance is_stop release_stop x w (next_item out) (pending_error out) after⌝ ∗
       optional_owned denotes owns (next_item out) v ∗ runtime after (pending_error out))%I.

  Definition generic_next_spec (entry : binding Σ H V) : iProp Σ :=
    (□ ∀ p x w, ⌜supports CheckIterator (capabilities w x) = true⌝ -∗
       receiver p x -∗ runtime w None -∗ run entry p (generic_next_post p x w))%I.

  Lemma next_outcome_equiv p x w v :
    generic_next_post p x w v ⊣⊢
    (receiver p x ∗ ∃ item err after,
       ⌜next_call advance is_stop release_stop x w item err after⌝ ∗
       optional_owned denotes owns item v ∗ runtime after err)%I.
  Proof.
    iSplit; iIntros "[$ Hpost]".
    - iDestruct "Hpost" as (out after Hnext) "Hresult".
      iExists (next_item out), (pending_error out), after. by iFrame.
    - iDestruct "Hpost" as (item err after Hnext) "Hresult". destruct err as [e|].
      + destruct (next_error _ _ _ _ _ _ _ _ Hnext) as [-> _]. iExists (Raised e), after. by iFrame.
      + iExists (Returned item), after. by iFrame.
  Qed.

  Lemma next_raised_effect x w e mid item err after :
    (forall out final, advance x w out final -> out = Raised e /\ final = mid) ->
    next_call advance is_stop release_stop x w item err after ->
    item = None /\ (if is_stop e then err = None /\ release_stop e mid after
                    else err = Some e /\ after = mid).
  Proof.
    intros Hknown Hnext. destruct Hnext as [item after Ha|e' pending after Ha Hs Hr|e' after Ha Hs];
      destruct (Hknown _ _ Ha) as [He Hw]; inversion He; subst; rewrite Hs; done.
  Qed.

  Lemma run_next_raised entry p x w e mid :
    supports CheckIterator (capabilities w x) = true ->
    (forall out final, advance x w out final -> out = Raised e /\ final = mid) ->
    generic_next_spec entry -∗ receiver p x -∗ runtime w None -∗
    run entry p (λ v, receiver p x ∗ optional_owned denotes owns None v ∗
      if is_stop e then ∃ after, ⌜release_stop e mid after⌝ ∗ runtime after None
      else runtime mid (Some e))%I.
  Proof.
    iIntros (Hiter Hknown) "#Hapi Hp Hw". iApply (run_wand with "(Hapi [//] Hp Hw)").
    iIntros (v) "Hpost". iEval (rewrite next_outcome_equiv) in "Hpost".
    iDestruct "Hpost" as "[$ Hpost]". iDestruct "Hpost" as (item err after Hnext) "[Href Hw]".
    destruct (next_raised_effect _ _ _ _ _ _ _ Hknown Hnext) as [-> He]. iFrame "Href".
    destruct (is_stop e).
    - destruct He as [-> Hrelease]. iExists after. by iFrame.
    - by destruct He as [-> ->].
  Qed.

  Lemma next_return_effect x w value final item err after :
    (forall out mid, advance x w out mid -> out = Returned value /\ mid = final) ->
    next_call advance is_stop release_stop x w item err after ->
    item = value /\ err = None /\ after = final.
  Proof.
    intros Hknown Hnext. destruct Hnext as [item after Ha|e pending after Ha _ _|e after Ha _];
      destruct (Hknown _ _ Ha) as [He Hw]; inversion He; subst; done.
  Qed.

  Lemma run_next_return entry p x w value final :
    supports CheckIterator (capabilities w x) = true ->
    (forall out mid, advance x w out mid -> out = Returned value /\ mid = final) ->
    generic_next_spec entry -∗ receiver p x -∗ runtime w None -∗
    run entry p (λ v, receiver p x ∗ optional_owned denotes owns value v ∗ runtime final None)%I.
  Proof.
    iIntros (Hiter Hknown) "#Hapi Hp Hw". iApply (run_wand with "(Hapi [//] Hp Hw)").
    iIntros (v) "Hpost". iEval (rewrite next_outcome_equiv) in "Hpost".
    iDestruct "Hpost" as "[$ Hpost]". iDestruct "Hpost" as (item err after Hnext) "[Href Hw]".
    destruct (next_return_effect _ _ _ _ _ _ _ Hknown Hnext) as [-> [-> ->]]. by iFrame.
  Qed.
End Iteration.
