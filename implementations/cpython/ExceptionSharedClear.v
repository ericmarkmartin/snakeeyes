From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ExceptionFields.
From SnakeEyes.CAPI Require Import Unary Reference.
From SnakeEyes.CPython Require Import Increment Immortal ReferenceWrappers ReferenceCounts
  ReleaseCode ReleaseCounts DropContinuation SharedCount ExceptionFieldCell ExceptionFieldPromote
  ExceptionFieldAssign ExceptionContextWrite SuspendedIndicator.
From SnakeEyes.Examples.Fields Require Import Code.
Require SnakeEyes.Examples.Fields.Proof SnakeEyes.Examples.Fields.Protect.

Local Open Scope Z_scope.

Record clear_symbols := ClearSymbols {
  cs_take : loc;
  cs_put : loc;
  cs_clear : loc;
  cs_read : loc;
  cs_reader : exception_reader;
  cs_write : loc;
  cs_cast : loc;
  cs_xdec : loc;
  cs_dealloc : loc;
  cs_drop : loc
}.

Definition cleared_word n := shared_step (shared_step (incremented n)).

Lemma clear_shared_counts n :
  1 < n -> 1 < incremented n /\ 1 < shared_step (incremented n).
Proof.
  rewrite /shared_step /incremented. change (max_int u32) with 4294967295.
  destruct (immortal _); lia.
Qed.

Lemma shared_matches refs n :
  1 < n -> count_matches (S refs) n -> count_matches refs (shared_step n).
Proof.
  intros Hn Hrefs. rewrite /shared_step. destruct (immortal n) eqn:Hi.
  - apply immortal_sticky; first done. by rewrite /immortal bool_decide_eq_true in Hi.
  - apply mortal_release; [done|done|lia].
Qed.

Lemma cleared_matches refs n :
  1 < n -> count_matches (S refs) n -> count_matches refs (cleared_word n).
Proof.
  intros Hn Hrefs. destruct (clear_shared_counts n Hn) as [Hinc Hfirst].
  apply shared_matches; first done. apply shared_matches; first done. by apply count_increment.
Qed.

Section Shared.
  Context `{!refinedcG Σ}.
  Local Notation cell p v := (exception_cell p (Link ContextLink) v).

  Definition clear_entries_at e :=
    (fntbl_entry (cs_clear e) (impl_client_clear_context (cs_read e) (cs_write e) (cs_drop e)) ∗
      exception_reads (Link ContextLink) (cs_read e) (cs_reader e) ∗
      context_writes (cs_write e) (cs_cast e) (cs_xdec e) (cs_dealloc e) ∗
      fntbl_entry (cs_drop e) (impl_Py_DecRef (cs_xdec e)))%I.

  (* This footprint deliberately leaves the receiver's count outside.
     The target word is shared with an independent owner. Only the
     target's count and the receiver's context field can change. *)
  Lemma wp_clear_shared e p q n :
    q ≠ NULL_loc -> 1 < n ->
    clear_entries_at e -∗ cell p (val_of_loc q) -∗ count_words q n -∗
    WP call_ptr (cs_clear e) p {{ _, cell p (val_of_loc NULL_loc) ∗ count_words q (cleared_word n) }}.
  Proof.
    iIntros (Hq Hn) "(Hfn & Hread & (Hwrite & Hcast & #Hxdecref) & Hdrop) Hcell [Hlo Hhi]".
    destruct (clear_shared_counts _ Hn) as [Hinc Hfirst].
    iApply (Proof.wp_client_clear_context_body with "Hfn").
    iApply (wp_exception_get_counted _ _ _ _ _ _ _ (val_to_of_loc q) with "Hread Hcell").
    iIntros "Hcell". rewrite /promote_field /= decide_False; last done.
    iExists n. iFrame "Hlo". iSplit; first by iPureIntro; lia.
    iIntros "Hlo !>". iSplit; first by iPureIntro; eexists; apply val_to_of_loc.
    iApply (wp_exception_assignment None _ _ _ _ _ _ (ex_intro _ _ (val_to_of_loc NULL_loc))
      with "Hwrite Hcast").
    iExists (val_of_loc q). iFrame "Hcell". iIntros "Hcell".
    iPoseProof (wp_xdec_nonnull _ _ q (count_words q (shared_step (incremented n)))
      with "Hxdecref [Hlo Hhi]") as "Hfirst".
    { by iApply (can_release_shared _ _ _ Hinc with "[$Hlo $Hhi]"). }
    iApply (wp_wand with "Hfirst"). iIntros (_) "Hcount".
    iApply (wp_reference_void _ _ _ _ _ (val_to_of_loc q) with "Hdrop").
    iApply (wp_xdec_nonnull with "Hxdecref").
    iApply (can_release_mono with "[Hcount]").
    - by iApply (can_release_shared _ _ _ Hfirst with "Hcount").
    - by iIntros "$".
  Qed.

  Definition protected_clear_entries tls client e :=
    (fntbl_entry client (impl_client_protected_clear (cs_take e) (cs_put e) (cs_clear e)) ∗
      suspend_entries tls (cs_take e) (cs_put e) (cs_xdec e) ∗ clear_entries_at e)%I.

  Theorem wp_protected_shared {E : Type} (owned : loc -> E -> iProp Σ)
      tls thread err client e p q n :
    q ≠ NULL_loc -> 1 < n ->
    protected_clear_entries tls client e -∗ indicator_cells owned tls thread err -∗
    cell p (val_of_loc q) -∗ count_words q n -∗
    WP call_ptr client p {{ _, indicator_cells owned tls thread err ∗
      cell p (val_of_loc NULL_loc) ∗ count_words q (cleared_word n) }}.
  Proof.
    iIntros (Hq Hn) "(Hfn & Hsuspend & Hclear) Hthread Hcell Hcount".
    iApply (Protect.wp_client_protected_clear_body with "Hfn").
    iApply (wp_suspend_indicator with "Hsuspend Hthread"). iIntros "Hthread".
    iPoseProof (wp_clear_shared _ _ _ _ Hq Hn with "Hclear Hcell Hcount") as "Hrun".
    iApply (wp_wand with "Hrun"). by iIntros (_) "$".
  Qed.
End Shared.
