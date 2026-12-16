From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ParseArgs ArgumentSlots.
From SnakeEyes.Iris Require Import Contract ArgumentSlots.
From SnakeEyes.CAPI Require Import Stack ParseArgs ArgumentSlots.

Section Word.
  Context `{!refinedcG Σ}.

  (* A request to overwrite exactly one pointer-sized C cell. It is
     discharged by an assignment below. Physical stores do not occur
     as ghost updates. *)
  Definition put : binding Σ (loc * val) unit.
  Proof.
    refine {| run := λ q Φ, (∃ old, cell q.1 old ∗ (cell q.1 q.2 -∗ Φ tt))%I |}.
    iIntros (q Φ Ψ) "H Hk". iDestruct "H" as (old) "[Hp H]". iExists old.
    iFrame. iIntros "Hp". by iApply "Hk"; iApply "H".
  Defined.

  Lemma word_store : ⊢ can_store cell put.
  Proof. iIntros "!>" (p old value) "Hp". iExists old. iSplitL "Hp"; first done. by iIntros "$". Qed.

  Lemma wps_put Q Φ p x s :
    run put (p,val_of_loc x) (λ _, WPs s {{ Q, Φ }}) -∗
    WPs (Val p <-{PtrOp} Val x; s) {{ Q, Φ }}.
  Proof.
    iDestruct 1 as (old) "[[[%Hp %Hv] Hp] Hk]".
    iApply (wps_store _ _ _ PtrOp _ _ with "[Hp]"); first apply val_of_loc_n_length.
    - iExists old. by iFrame.
    - iIntros (_) "Hp". iApply "Hk". iFrame. iPureIntro.
      split; [done|apply val_of_loc_n_length].
  Qed.

  Context {Id : Type}.
  Variable address : Id -> loc.
  Implicit Types (ps : list loc) (updates : list (option Id)).

  Fixpoint assignments ps updates (tail : stmt) {struct updates} : stmt :=
    match updates, ps with
    | [], _ | _, [] => tail
    | None :: rest, _ :: qs => assignments qs rest tail
    | Some x :: rest, p :: qs =>
        (Val p <-{PtrOp} Val (address x); assignments qs rest tail)%E
    end.

  (* Skip omitted positions and preserve the untouched suffix. *)
  Lemma wps_assignments Q Φ ps updates tail :
    run (write (encode address) put) (ps,updates) (λ _, WPs tail {{ Q, Φ }}) -∗
    WPs (assignments ps updates tail) {{ Q, Φ }}.
  Proof.
    revert ps. induction updates as [|[x|] rest IH]; intros ps; first by iIntros "$".
    - destruct ps as [|p qs]; first by iIntros "[]".
      iIntros "H". iApply wps_put. iApply (run_wand put with "H").
      iIntros (_) "H". by iApply IH.
    - destruct ps as [|p qs]; first by iIntros "[]". apply IH.
  Qed.

  Lemma wps_prefix Q Φ ps old updates tail :
    (length updates <= length ps)%nat ->
    cells ps old -∗
    (cells ps (apply_writes address old updates) -∗ WPs tail {{ Q, Φ }}) -∗
    WPs (assignments ps updates tail) {{ Q, Φ }}.
  Proof.
    iIntros (Hlen) "Hs Hk". iApply wps_assignments.
    rewrite patch_words. iApply (run_write cell (encode address) put ps old updates _
      Hlen with "[] Hs Hk"). iApply word_store.
  Qed.
End Word.
