From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Calls Iteration IteratorObjects
  IteratorDispatch Search IterSearch.
From SnakeEyes.Iris Require Import Contract Effects Publication Methods LengthConversion
  RootedOperation ExceptionFilter IteratorNext Comparison ItemCalls Loop Scan.

Section Steps.
  Context {Σ : gFunctors} {W O S E : Type}.
  Variable p : search_protocol W O S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation result := (api_result O E).
  Local Notation receiver := (logical_handle hold).
  Local Notation iterators := (search_iterators p).
  Local Notation valid := (λ w it, iterator_valid iterators Synchronous w it = true).
  Local Notation model := (iterator_search p).
  Local Notation get := (get_iterator iterators Synchronous).
  Local Notation acquire := (binding Σ O result).
  Local Notation next := (binding Σ O (api_result (option O) E)).
  Local Notation cmp := (binding Σ (O * O * comparison) (api_result bool E)).
  Local Notation diagnose := (binding Σ (O * E) E).

  Definition diagnostic_spec (replace : diagnose) : iProp Σ :=
    (□ ∀ x original w, ⌜search_type_error p original = true⌝ -∗
      hold x -∗ runtime w (Some original) -∗
      run replace (x,original) (λ e, ∃ after, ⌜not_iterable p x original w e after⌝ ∗
        hold x ∗ runtime after (Some e)))%I.

  Definition acquisition_binding (entry : acquire) (test : binding Σ E bool)
      (replace : diagnose) : acquire.
  Proof.
    refine {| run := λ x Φ, run entry x (λ out, match out with
    | Returned it => Φ (Returned it)
    | Raised e => run test e (λ b, if b then run replace (x,e) (λ new, Φ (Raised new))
                                   else Φ (Raised e))
    end) |}.
    iIntros (x Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros ([it|e]) "H".
    - by iApply "Hk".
    - iApply (run_wand with "H"). iIntros ([|]) "H".
      + iApply (run_wand with "H"). iIntros (new) "H". by iApply "Hk".
      + by iApply "Hk".
  Defined.

  (* Obtain the iterator through the ordinary protocol. Only the
     TypeError branch replaces its pending error and may change state. *)
  Lemma implement_acquisition entry test replace :
    rooted_operation runtime hold get entry -∗
    exception_test_spec runtime (search_type_error p) test -∗ diagnostic_spec replace -∗
    acquisition_spec model runtime hold hold valid (acquisition_binding entry test replace).
  Proof.
    iIntros "#Hget #Htest #Hreplace !>" (x w) "Hx Hw".
    iApply (run_wand entry with "(Hget Hx Hw)"). iIntros (out) "H".
    iDestruct "H" as (mid Hget) "([Hx Hit] & Hw)". destruct out as [it|e].
    - iExists mid. iFrame. iSplit; first by iPureIntro; apply acquired.
      iPureIntro. exact (proj2 (proj2 Hget)).
    - iApply (run_wand test with "(Htest Hw)"). iIntros (b) "(-> & Hw)".
      destruct (search_type_error p e) eqn:Htype.
      + iApply (run_wand replace with "(Hreplace [//] Hx Hw)"). iIntros (new) "H".
        iDestruct "H" as (after Hfail) "[Hx Hw]". iExists after. iFrame.
        iPureIntro. apply acquire_error. right. by exists e, mid.
      + iExists mid. iFrame. iPureIntro. apply acquire_error. by left.
  Qed.

  Definition observation_binding (read : next) (compare : cmp) (drop : binding Σ O unit)
      : binding Σ (O * O) (api_result (option bool) E).
  Proof.
    refine {| run := λ a Φ, run read a.1 (λ out, match out with
    | Raised e => Φ (Raised e)
    | Returned None => Φ (Returned None)
    | Returned (Some item) => run compare (item,a.2,Equal) (λ test, run drop item (λ _,
        match test with
        | Returned b => Φ (Returned (Some b))
        | Raised e => Φ (Raised e)
        end))
    end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros ([[item|]|e]) "H".
    - iApply (run_wand with "H"). iIntros (test) "H".
      iApply (run_wand with "H"). iIntros (u) "H". destruct test; by iApply "Hk".
    - by iApply "Hk".
    - by iApply "Hk".
  Defined.

  (* Keep the cursor while comparing. The item goes first, and
     releasing it can reenter the runtime before the next observation. *)
  Lemma implement_observation read compare drop :
    next_entry_spec runtime receiver hold (features (iterator_objects iterators))
      (search_next p) read -∗
    generic_rich_bool_spec (search_comparison p) runtime receiver eq compare -∗
    drop_value_spec runtime hold (release_item p) drop -∗
    observation_spec model runtime hold hold valid (observation_binding read compare drop).
  Proof.
    iIntros "#Hnext #Hcompare #Hdrop !>" (it key w Hvalid) "Hit Hkey Hw".
    iPoseProof ("Hnext" $! it it w with "[//] [Hit] Hw") as "H"; first by iFrame.
    iApply (run_wand read with "H"). iIntros (out) "H".
    iDestruct "H" as (mid Hnext) "([[_ Hit] Hitem] & Hw)".
    destruct out as [[item|]|e].
    - iPoseProof ("Hcompare" $! item key Equal item key Equal mid
        with "[//] [Hitem] [Hkey] Hw") as "H"; [by iFrame|by iFrame|].
      iApply (run_wand compare with "H"). iIntros (test) "H".
      iDestruct "H" as (first Hcmp) "([[_ Hitem] [_ Hkey]] & Hw)".
      iApply (run_wand drop with "(Hdrop Hitem Hw)"). iIntros (u) "H".
      iDestruct "H" as (after Hdrop) "Hw". destruct test as [b|e]; iExists after; iFrame.
      + iPureIntro. exists (Returned (Some item)), mid. split; first done.
        exists first. split; last done. by exists (Returned b), first.
      + iPureIntro. exists (Returned (Some item)), mid. split; first done.
        apply comparison_error. by exists first.
    - iExists mid. iFrame. iPureIntro. by exists (Returned None), mid.
    - iExists mid. iFrame. iPureIntro. by exists (Raised e), mid.
  Qed.

  (* The one loop invariant also covers resumptions after truth
     callbacks, item finalizers and stop-exception cleanup. *)
  Lemma implement_ordinary_scan limit op entry test replace read compare drop raise close body :
    scan_safe limit model op valid ->
    rooted_operation runtime hold get entry -∗
    exception_test_spec runtime (search_type_error p) test -∗ diagnostic_spec replace -∗
    next_entry_spec runtime receiver hold (features (iterator_objects iterators))
      (search_next p) read -∗
    generic_rich_bool_spec (search_comparison p) runtime receiver eq compare -∗
    drop_value_spec runtime hold (release_item p) drop -∗
    reject_spec model runtime raise -∗
    drop_value_spec runtime hold (release_iterator iterators) close -∗
    unfolds_loop (scan_binding limit op (observation_binding read compare drop) raise close) body -∗
    item_call_spec runtime hold hold no_loan (iter_search limit model op)
      (iter_binding (acquisition_binding entry test replace) body).
  Proof.
    iIntros (Hsafe) "Hget Htest Hreplace Hnext Hcmp Hdrop Hraise Hclose Hbody".
    iApply (implement_iter_search limit model op runtime hold hold valid
      (acquisition_binding entry test replace) body (observation_binding read compare drop)
      raise close Hsafe with "[Hget Htest Hreplace] [Hnext Hcmp Hdrop] Hraise Hclose Hbody").
    - by iApply (implement_acquisition with "Hget Htest Hreplace").
    - by iApply (implement_observation with "Hnext Hcmp Hdrop").
  Qed.
End Steps.
