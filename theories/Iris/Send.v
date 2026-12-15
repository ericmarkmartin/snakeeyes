From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Protocol IteratorObjects Send.
From SnakeEyes.Iris Require Import Contract.

Section Calls.
  Context {Σ : gFunctors} {W O E H : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.

  Definition iterator_args (handles : H * H) (xs : O * O) : iProp Σ :=
    (receiver handles.1 xs.1 ∗ receiver handles.2 xs.2)%I.

  Variable constructors : iterator_model W O E.

  Definition generic_seq_iter (entry : binding Σ H (api_result O E)) :=
    unary_spec runtime receiver
      (λ x, create_iterator constructors (ByIndex x)) entry.

  Definition generic_call_iter (entry : binding Σ (H * H) (api_result O E)) :=
    unary_spec runtime iterator_args
      (λ xs, create_iterator constructors (ByCall xs.1 xs.2)) entry.

  Lemma run_call_iter entry p q x sentinel w :
    generic_call_iter entry -∗ receiver p x -∗ receiver q sentinel -∗ runtime w None -∗
    run entry (p,q) (λ out, receiver p x ∗ receiver q sentinel ∗ ∃ after,
      ⌜match out with
       | Returned it => inspect constructors after it = Some (Until x sentinel) /\
                        supports CheckIterator (features constructors after it) = true
       | Raised _ => True end⌝ ∗ runtime after (pending_error out))%I.
  Proof.
    iIntros "Hapi Hp Hq Hw". iApply (run_unary _ _ _ _ _ (x,sentinel) with "Hapi [Hp Hq] Hw").
    { rewrite /iterator_args /=. by iFrame. }
    iIntros (out after Hcall) "[Hp Hq] Hw". iFrame "Hp Hq". iExists after. iFrame.
    iPureIntro. destruct out; last done. exact (created_cursor _ _ _ _ _ Hcall).
  Qed.

  Variable m : send_model W O E.

  Definition generic_send_spec (entry : binding Σ (H * H) (send_result O E)) :=
    unary_spec runtime iterator_args (λ xs, send_call m xs.1 xs.2) entry.

  Lemma run_send_stopped entry p q it w e mid :
    has_send m w it = false ->
    supports CheckIterator (capabilities m w it) = true ->
    (forall raw final, advance m it w raw final -> raw = Raised e /\ final = mid) ->
    is_stop m e = true ->
    generic_send_spec entry -∗ receiver p it -∗ receiver q (none_object m) -∗ runtime w None -∗
    run entry (p,q) (λ out, ⌜out = Returned (Completed, stop_value m e mid)⌝ ∗
      receiver p it ∗ receiver q (none_object m) ∗
      ∃ after, ⌜take_stop m e mid (stop_value m e mid) after⌝ ∗ runtime after None)%I.
  Proof.
    iIntros (Hslot Hiter Hadvance Hstop) "Hapi Hp Hq Hw".
    iApply (run_unary _ _ _ _ _ (it,none_object m) with "Hapi [Hp Hq] Hw").
    { rewrite /iterator_args /=. by iFrame. }
    iIntros (out after Hcall) "[Hp Hq] Hw".
    destruct (send_return_value _ _ _ _ _ _ _ Hslot Hiter Hadvance Hstop Hcall) as [-> Htake].
    iFrame "Hp Hq". iSplit; first done. iExists after. by iFrame.
  Qed.
End Calls.
