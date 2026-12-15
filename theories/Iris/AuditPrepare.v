From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Indexed Audit AuditPlan.
From SnakeEyes.Iris Require Import Contract Effects Bind Methods LengthConversion BuildJob.

(* Py_VaBuildValue returns an owned object. Inspect that object in the
   post-conversion world. For a tuple the root goes straight to the
   notification. Otherwise keep it through packing and drop it even
   when packing failed. *)
Section Prepare.
  Context {Σ : gFunctors} {W O C E : Type}.
  Variable m : audit_model W O C E.
  Variable pack : list O -> effect W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation result := (api_result O E).
  Variable test : binding Σ O bool.
  Variable singleton : binding Σ O result.
  Variable drop : binding Σ O unit.
  Variable empty : program Σ result.

  Definition is_tuple w x :=
    match contents (tuple_ops m) TuplePayload w x with Some _ => true | None => false end.

  Definition test_spec :=
    (□ ∀ x w, hold x -∗ runtime w None -∗ run test x (λ ok,
       ⌜ok = is_tuple w x⌝ ∗ hold x ∗ runtime w None))%I.

  Definition singleton_spec :=
    (□ ∀ x w, hold x -∗ runtime w None -∗
      run_effect runtime singleton x (packed m pack [x]) w
        (λ out _, hold x ∗ success_refs hold out))%I.

  Definition spec :=
    (test_spec ∗ singleton_spec ∗ drop_value_spec runtime hold (release m) drop ∗
      □ ready runtime hold (Job (empty_args m) empty emp))%I.

  Definition ensure_tuple : binding Σ O result :=
    dispatch (λ x, invoke test x (λ ok,
      if ok then finish (Returned x) else invoke (cleanup_binding singleton drop) x finish)).

  Lemma checked x w :
    test_spec -∗ singleton_spec -∗ drop_value_spec runtime hold (release m) drop -∗
    hold x -∗ runtime w None -∗
    run_effect runtime ensure_tuple x (wrap m pack x) w
      (λ out _, success_refs hold out).
  Proof.
    iIntros "#Htest #Hpack #Hdrop Hx Hw".
    iApply (run_wand with "(Htest Hx Hw)"). iIntros (ok) "(-> & Hx & Hw)".
    rewrite /is_tuple /wrap. destruct (contents (tuple_ops m) TuplePayload w x).
    - iExists w. by iFrame.
    - iApply (run_cleanup with "(Hpack Hx Hw)").
      iIntros (out mid _) "[Hx Hr] Hw". iApply (run_wand with "(Hdrop Hx Hw)").
      iIntros (_) "H". iDestruct "H" as (after Hrelease) "Hw". iExists after. by iFrame.
  Qed.

  Definition prepare_code (has_args : bool) (body : program Σ result) :=
    if has_args then chain_binding body ensure_tuple else empty.

  Theorem wrap_job j :
    spec -∗ ready runtime hold j -∗
    ready runtime hold (Job (AuditPlan.prepare m pack true (action j))
      (prepare_code true (code j)) (returns j)).
  Proof.
    iIntros "(#Ht & #Hp & #Hd & _) Hj" (w) "Hw".
    iApply (run_chain with "(Hj Hw)").
    - by iIntros (e final _) "H".
    - iIntros (x mid _) "[Hback Hx] Hw".
      iPoseProof (checked x mid with "Ht Hp Hd Hx Hw") as "H".
      iApply (run_effect_wand with "H").
      by iIntros (out final _) "Hr"; iFrame.
  Qed.

  Theorem no_arguments task body (P : iProp Σ) :
    spec -∗ P -∗
    ready runtime hold (Job (AuditPlan.prepare m pack false task)
      (prepare_code false body) P).
  Proof.
    iIntros "(_ & _ & _ & #Hempty) HP" (w) "Hw".
    iApply (run_effect_wand with "(Hempty Hw)").
    iIntros (out final _) "[_ Hr]". by iFrame.
  Qed.
End Prepare.
