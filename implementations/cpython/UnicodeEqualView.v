From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Unary Stack StringBuffers.
From SnakeEyes.CPython Require Import Fields ReserveCells ASCIIMask UnicodeState UnicodeClass
  UnicodeJoinSource UnicodeJoinProbe UTF8ViewFlags UTF8ViewFields UTF8ViewRead UnicodeEqualMemory.

Local Open Scope Z_scope.

Definition ue_local (api a : loc) := Call (Val api) [use{PtrOp} (Val a)]%E.

Section View.
  Context `{!refinedcG Σ}.

  (* The direct ASCII branch never reads the cache. On the cold
     non-ASCII branch the length field may contain any signed word. *)
  Definition ue_cache p x (saved : option text) : iProp Σ :=
    if class_ascii (ui_class x) then emp%I else
    match saved with
    | None => (∃ n, view_cache p NULL_loc n)%I
    | Some t => (∃ k α xs, ⌜t = byte_val <$> xs⌝ ∗
        view_cache p k (character_count t) ∗ k ↦{α} terminated xs)%I
    end.

  Lemma ue_view_loan p x k n :
    class_ascii (ui_class x) = false ->
    uj_source p x -∗ view_cache p k n -∗ view_meta p k n ∗
      (view_meta p k n -∗ uj_source p x ∗ view_cache p k n).
  Proof.
    iIntros (Ha) "(%Hshape & Hlen & Hstate & Hrest) Hcache".
    have Hinline : utf8_inline (ui_bits x) = false.
    { rewrite /utf8_inline (proj1 Hshape) Ha. apply bool_decide_eq_false_2. by intros [H _]. }
    iDestruct (state_byte_share with "Hstate") as "[Hstate Hsave]".
    iSplitL "Hstate Hcache".
    { iExists (ui_bits x). rewrite Hinline /view_route. by iFrame. }
    iIntros "(%other & Hother & Hroute)".
    iDestruct (state_byte_agree with "Hsave Hother") as %<-.
    rewrite Hinline /view_route. by iFrame.
  Qed.

  Lemma ue_view_data e a p k n :
    view_entries e -∗
    reads_ptr (pointer_word a p ∗ view_meta p k n) (ue_local (view_pointer e) a) k.
  Proof.
    iIntros "#He !>" (Φ) "[[%Ha Ha] Hmeta] Hnext".
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof (wp_PyUnicode_UTF8 with "He Hmeta") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[-> Hmeta]".
    by iApply ("Hnext" with "[$Ha $Hmeta]").
  Qed.

  Definition ue_warm a p k t α xs :=
    (pointer_word a p ∗ view_meta p k (character_count t) ∗ k ↦{α} terminated xs)%I.

  Lemma ue_warm_buffer a p k t α xs :
    t = byte_val <$> xs -> ⊢ ue_buffer k t (ue_warm a p k t α xs).
  Proof.
    iIntros (Hx) "!> (Ha & Hview & Hdata)".
    rewrite /terminated fmap_app heap_mapsto_app.
    iDestruct "Hdata" as "[Hbytes Hend]". iExists α, xs. iSplit; first done.
    iFrame "Hbytes". iIntros "Hbytes". rewrite /ue_warm /terminated fmap_app heap_mapsto_app.
    by iFrame.
  Qed.

  Lemma ue_warm_reads e a p k t α xs :
    view_entries e -∗
    uj_value (ue_warm a p k t α xs) (ue_local (view_length e) a) i64 (character_count t) ∗
    reads_ptr (ue_warm a p k t α xs) (ue_local (view_pointer e) a) k.
  Proof.
    iIntros "#He". iSplit.
    - iIntros "!>" (Φ) "([%Ha Ha] & Hmeta & Hdata) Hnext".
      iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
      iPoseProof (wp_PyUnicode_UTF8_LENGTH with "He Hmeta") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (v) "[%Hv Hmeta]".
      iApply ("Hnext" with "[] [Ha Hmeta Hdata]"); first done. by iFrame.
    - iIntros "!>" (Φ) "(Ha & Hmeta & Hdata) Hnext".
      iPoseProof (ue_view_data _ a p k (character_count t) with "He") as "#Hread".
      iApply ("Hread" with "[$Ha $Hmeta]"). iIntros "[Ha Hmeta]".
      iApply "Hnext". by iFrame.
  Qed.
End View.
