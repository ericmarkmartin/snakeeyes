From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Codecs StringMutation.
From SnakeEyes.Iris Require Import ReuseInput StringMutation.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Reference Binding CheckedPointer ObjectCall
  StringMutation.
From SnakeEyes.Examples.StringMutation Require Import History.

Section Effects.
  Context {W O E : Type}.
  Variable model : mutation_model W O E.
  Local Notation join := (Runtime.StringMutation.concat model (max_int ssize_t) ByteArray).

  (* On a second-call failure, the first result must be released under
     the new pending error. On success, return the first result and
     release the second one under a clear indicator. *)
  Definition history_effect x y w (out : api_result O E) after :=
    (∃ err, join x x w (Raised err) after ∧ out = Raised err) ∨
    (∃ saved mid second final,
      join x x w (Returned saved) mid ∧ join x y mid second final ∧
      match second with
      | Raised err => release model saved (Some err) final after ∧ out = Raised err
      | Returned next => release model next None final after ∧ out = Returned saved
      end).
End Effects.

Section Contract.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : mutation_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.

  Definition history_post p q x y w v :=
    (receiver p x ∗ receiver p x ∗ receiver q y ∗
      object_post runtime owned (history_effect model x y w) v)%I.

  Lemma run_history api drop p q x y w :
    concat_api model runtime receiver owned api -∗
    decref_spec runtime owned (release model) drop -∗ owned_test owned wp_if_precond -∗
    receiver p x -∗ receiver p x -∗ receiver q y -∗ runtime w None -∗
    history_steps api drop p q (history_post p q x y w).
  Proof.
    iIntros "Hapi #Hdrop #Htest Hp Hp' Hq Hw".
    iEval (rewrite /concat_api /concat_spec -object_call_equiv) in "Hapi".
    iDestruct "Hapi" as "#Hapi".
    iPoseProof ("Hapi" $! (p,p) (x,x) w with "[$Hp $Hp'] Hw") as "Hcall".
    iApply (wp_wand with "Hcall").
    iIntros (v) "([Hp Hp'] & %out & %mid & %Hsaved & Hout)".
    destruct out as [saved|err]; iDestruct "Hout" as "[Href Hmid]"; last first.
    { iLeft. iFrame "Href Hp Hp' Hq". iExists (Raised err), mid.
      iSplit; first by iPureIntro; left; exists err.
      rewrite /new_ref_result /=. iFrame. iPureIntro. apply val_to_of_loc. }
    iDestruct "Href" as (s [Hv Hs]) "Hsaved".
    iDestruct ("Htest" with "Hsaved") as "[Ht Hsaved]".
    iRight. iExists s. iSplit; first done. iFrame "Ht".
    iPoseProof ("Hapi" $! (p,q) (x,y) mid with "[$Hp $Hq] Hmid") as "Hcall".
    iApply (wp_wand with "Hcall").
    iIntros (z) "([Hp Hq] & %second & %final & %Hsecond & Hout)".
    destruct second as [next|err]; iDestruct "Hout" as "[Href Hfinal]".
    - iDestruct "Href" as (n [Hz Hn]) "Hnext".
      iDestruct ("Htest" with "Hnext") as "[Ht Hnext]".
      iRight. iExists n. iSplit; first done. iFrame "Ht".
      iPoseProof ("Hdrop" $! (val_of_loc n) (Some next) final None
        with "[Hnext] Hfinal") as "Hcall".
      { iExists n. iFrame. iPureIntro. split; [apply val_to_of_loc|done]. }
      iApply (wp_wand with "Hcall"). iIntros (u) "(%after & %Hrelease & Hafter)".
      iFrame "Hp Hp' Hq". iExists (Returned saved), after. iSplit.
      { iPureIntro. right. by exists saved, mid, (Returned next), final. }
      rewrite /new_ref_result /=. iFrame "Hafter".
      iExists s. iFrame. iPureIntro. split; [apply val_to_of_loc|done].
    - iLeft. iFrame "Href".
      iPoseProof ("Hdrop" $! (val_of_loc s) (Some saved) final (Some err)
        with "[Hsaved] Hfinal") as "Hcall".
      { iExists s. iFrame. iPureIntro. split; [apply val_to_of_loc|done]. }
      iApply (wp_wand with "Hcall"). iIntros (u) "(%after & %Hrelease & Hafter)".
      iFrame "Hp Hp' Hq". iExists (Raised err), after. iSplit.
      { iPureIntro. right. by exists saved, mid, (Raised err), final. }
      rewrite /new_ref_result /=. iFrame. iPureIntro. apply val_to_of_loc.
  Qed.
End Contract.
