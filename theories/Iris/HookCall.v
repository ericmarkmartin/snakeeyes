From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects HookBody.
From SnakeEyes.Iris Require Import Contract Effects Methods Loan Argument OperatorPhase
  ResultLoan ScalarLoan LengthConversion Consumption Realization RealizeEffects.

Section Hook.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable p : profile W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation maybe := (accepted_ref hold).
  Local Notation reply := (api_result O E).
  Variable read : binding Σ O (api_result (option O) E).
  Variable miss : binding Σ O reply.
  Variable call : binding Σ (hook_args O) reply.
  Variable drop : binding Σ O unit.

  (* A hit is itself an owned reference. A miss retains only the
     original key loan, used to construct the exception. *)
  Definition require_hit := dependent_binding (λ a : O * option O,
    match a.2 with
    | Some x => pure_binding (λ _,x)
    | None => reindex_binding miss fst
    end).
  Definition refresh_entry := result_entry read require_hit.

  Lemma refresh_ok :
    loan_operation runtime hold maybe (probe p) read -∗
    loan_operation runtime hold hold (λ name,reject (missing p name)) miss -∗
    loan_operation runtime hold hold (refresh p) refresh_entry.
  Proof.
    iIntros "#Hread #Hmiss".
    iApply (implement_result runtime hold maybe hold read require_hit (probe p)
      (λ name hit,match hit with Some x => succeed x | None => reject (missing p name) end)
      with "Hread []").
    iIntros "!>" (name [x|] w) "Hname Hx Hw".
    - iExists w. by iFrame.
    - by iApply ("Hmiss" with "Hname Hw").
  Qed.

  Lemma realize_refresh :
    realizable read -> realizable miss -> realizable refresh_entry.
  Proof.
    intros Hr Hm. apply realize_result; first done.
    intros [name [x|]] Φ; last exact (Hm name Φ).
    iIntros "H". iModIntro. by iExists (Returned x).
  Qed.

  Definition borrowed (a : hook_args O) :=
    (hold (key a) ∗ hold (fromlist a) ∗ hold (globals a) ∗ hold (function a))%I.

  Definition discarded :=
    cleanup_binding (pure_binding (E:=E) (λ _ : O,tt)) drop.
  Definition after_call := dependent_binding (λ a : hook_args O * O,
    chain_binding (reindex_binding discarded snd)
      (reindex_binding refresh_entry (λ _ : unit,key a.1))).
  Definition hook_entry := result_entry call after_call.

  Lemma discarded_ok :
    drop_value_spec runtime hold (release p) drop -∗
    consuming runtime hold scalar (discard p) discarded.
  Proof.
    iIntros "#Hdrop". iApply (consume_release runtime hold scalar
      (λ _,succeed tt) _ (release p) drop with "[] Hdrop").
    iIntros "!>" (x w) "Hx Hw". iExists w. by iFrame.
  Qed.

  (* The hook's result may have a finalizer which changes the module
     mapping. Retire it before doing the fresh read with the saved key. *)
  Theorem hook_ok :
    loan_operation runtime borrowed hold (invoke p) call -∗
    loan_operation runtime hold maybe (probe p) read -∗
    loan_operation runtime hold hold (λ name,reject (missing p name)) miss -∗
    drop_value_spec runtime hold (release p) drop -∗
    loan_operation runtime borrowed hold (run_hook p) hook_entry.
  Proof.
    iIntros "#Hcall #Hread #Hmiss #Hdrop".
    iPoseProof (refresh_ok with "Hread Hmiss") as "#Hrefresh".
    iPoseProof (discarded_ok with "Hdrop") as "#Hdiscard".
    iApply (implement_result runtime borrowed hold hold call after_call (invoke p)
      (λ args x,chain (discard p x) (λ _,refresh p (key args))) with "Hcall []").
    iIntros "!>" (a x w) "Ha Hx Hw".
    iApply (run_chain runtime discarded (reindex_binding refresh_entry (λ _ : unit,key a))
      x (discard p x) (λ _,refresh p (key a)) w _ _ with "[Ha Hx Hw]").
    - iApply (run_effect_frame with "Ha (Hdiscard Hx Hw)").
    - by iIntros (e mid _) "[$ _]".
    - iIntros ([] mid _) "[[Hkey Hrest] _] Hw".
      iApply (run_effect_wand with "(Hrefresh Hkey Hw)").
      iIntros (out t _) "[Hkey Hout]". by iFrame.
  Qed.

  Lemma realize_hook :
    realizable call -> realizable read -> realizable miss -> realizable drop ->
    realizable hook_entry.
  Proof.
    intros Hcall Hread Hmiss Hdrop.
    have Hd : realizable discarded by apply realize_cleanup; [apply realize_pure|done].
    have Hr := realize_refresh Hread Hmiss.
    apply realize_result; first done.
    intros [args x] Φ.
    exact (realize_chain _ _ Hd (realize_reindex _ (λ _ : unit,key args) Hr) x Φ).
  Qed.
End Hook.
