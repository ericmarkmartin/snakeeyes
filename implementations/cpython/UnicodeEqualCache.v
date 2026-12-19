From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import Fields TruthOps ReserveCells ASCIIMask MemCompare
  UnicodeClass UnicodeJoinSource UTF8ViewRead UnicodeEqualFrame UnicodeEqualView UnicodeEqualFast.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Cache.
  Context `{!refinedcG Σ}.
  Implicit Types (f : var_name -> loc) (Φ : val -> iProp Σ).

  Definition ue_views e links :=
    (⌜ue_view e = view_pointer links ∧ ue_cached_length e = view_length links⌝ ∗
      view_entries links)%I.

  (* This is the first cache access. A null pointer rules out
     both the cached length and the second pointer load. *)
  Lemma wps_ue_lookup e links a b c f p k n Φ :
    ue_views e links -∗ wp_if_precond k -∗ pointer_word a p -∗ view_meta p k n -∗
    (pointer_word a p -∗ view_meta p k n -∗
      WPs Goto (if bool_decide (k <> NULL_loc) then "#28" else "#29")
        {{ ue_blocks e a b c f, Φ }}) -∗
    WPs Goto "#1" {{ ue_blocks e a b c f, Φ }}.
  Proof.
    iIntros "[%Hlinks He] Hk Ha Hmeta Hnext".
    iPoseProof (ue_view_data _ a p k n with "He") as "#Hget".
    iEval (rewrite -(proj1 Hlinks)) in "Hget".
    ue_go. wps_bind. iApply wp_left_operand.
    iApply ("Hget" with "[$Ha $Hmeta]"). iIntros "[Ha Hmeta]".
    iApply (wp_not_null with "Hk"). destruct (bool_decide (k <> NULL_loc)).
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. by iApply ("Hnext" with "Ha Hmeta").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. by iApply ("Hnext" with "Ha Hmeta").
  Qed.

  Lemma wps_ue_hit e links a b c f p x t q β bs Φ :
    class_ascii (ui_class x) = false ->
    ue_views e links -∗ mem_compare (ue_memcmp e) -∗
    pointer_word a p -∗ pointer_word b q -∗ ue_measure c bs -∗ ue_stack f -∗
    uj_source p x -∗ ue_cache p x (Some t) -∗ q ↦{β} scan_bytes bs -∗
    (pointer_word a p -∗ pointer_word b q -∗ ue_measure c bs -∗ ue_stack f -∗
      uj_source p x -∗ ue_cache p x (Some t) -∗ q ↦{β} scan_bytes bs -∗
      Φ (i2v (same_text t (byte_val <$> bs)) i32)) -∗
    WPs Goto "#1" {{ ue_blocks e a b c f, Φ }}.
  Proof.
    iIntros (Hna) "[%Hlinks #Hentry] Hcmp Ha Hb Hc Hstack Hs Hcache Hstr Hnext".
    rewrite /ue_cache Hna. iDestruct "Hcache" as (k α xs Ht) "[Hcache Hbytes]".
    iDestruct (heap_mapsto_loc_in_bounds_0 with "Hbytes") as "#Hk".
    iDestruct (loc_in_bounds_ptr_in_range with "Hk") as %[Hlo _].
    have Hnonnull : k <> NULL_loc by intros ->; change (1 ≤ 0) in Hlo; lia.
    iDestruct (ue_view_loan _ _ _ _ Hna with "Hs Hcache") as "[Hmeta Hback]".
    iApply (wps_ue_lookup e links with "[$Hentry] [] Ha Hmeta"); [done|by iApply wp_if_precond_alloc|].
    iIntros "Ha Hmeta". rewrite bool_decide_eq_true_2; last done.
    iApply (wps_ue_cached _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (proj1 Hlinks) (proj2 Hlinks) Ht with "Hentry Hcmp Ha Hb Hc Hstack Hmeta Hbytes Hstr").
    iIntros "Ha Hb Hc Hstack Hmeta Hbytes Hstr".
    iDestruct ("Hback" with "Hmeta") as "[Hs Hcache]".
    iApply ("Hnext" with "Ha Hb Hc Hstack Hs [Hcache Hbytes] Hstr").
    iExists k, α, xs. by iFrame.
  Qed.

  Lemma wps_ue_miss e links a b c f p x Φ :
    class_ascii (ui_class x) = false ->
    ue_views e links -∗ pointer_word a p -∗ uj_source p x -∗ ue_cache p x None -∗
    (pointer_word a p -∗ uj_source p x -∗ ue_cache p x None -∗
      WPs Goto "#2" {{ ue_blocks e a b c f, Φ }}) -∗
    WPs Goto "#1" {{ ue_blocks e a b c f, Φ }}.
  Proof.
    iIntros (Hna) "Hentry Ha Hs Hcache Hnext".
    rewrite /ue_cache Hna. iDestruct "Hcache" as (n) "Hcache".
    iDestruct (ue_view_loan _ _ _ _ Hna with "Hs Hcache") as "[Hmeta Hback]".
    iApply (wps_ue_lookup with "Hentry [] Ha Hmeta"); first iApply wp_if_precond_null.
    iIntros "Ha Hmeta". rewrite bool_decide_eq_false_2; last by intros H; apply H.
    ue_go. iDestruct ("Hback" with "Hmeta") as "[Hs Hcache]".
    iApply ("Hnext" with "Ha Hs [Hcache]"). by iExists n.
  Qed.
End Cache.
