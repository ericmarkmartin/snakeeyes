From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Text StoredText Codecs StringMutation.
From SnakeEyes.CAPI Require Import CString Text StoredText StringMutation.
From SnakeEyes.Examples.WriteEqual Require Import Code Body.

Local Open Scope Z_scope.

Lemma replace_initialized (s : text) i ch :
  replace_at (map Some s) i (Some ch) = map Some (replace_at s i ch).
Proof. by rewrite /replace_at map_app firstn_map skipn_map. Qed.

Section API.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : mutation_model W O E.
  Variable mode : W -> O -> text_storage.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable building : storage -> loc -> O -> cells -> iProp Σ.
  Let handle := storage_ref owned building Characters.
  Let strings_model := strings (codecs model).

  Definition write_equal_result p q x old i ch bytes w v :=
    (byte_buffer q bytes ∗
     ((∃ err after,
       ⌜write model x old i ch w old (Raised err) after ∧ val_to_Z v i32 = Some (-1)⌝ ∗
       handle p x old ∗ runtime after (Some err)) ∨
      (∃ s after,
       ⌜write model x old i ch w (map Some s) (Returned tt) after ∧
         string_view strings_model after x s ∧
         val_to_Z v i32 = Some (stored_query strings_model mode false after x s bytes)⌝ ∗
       owned p x ∗ runtime after None)))%I.

  (* The receiver may still be under construction. The one write must
     be enough to expose a complete string before the comparison. *)
  Theorem wp_write_equal_api client equal store p iv cv q nv x old s i ch bytes w :
    val_to_Z iv i64 = Some i -> val_to_Z cv u32 = Some ch ->
    val_to_Z nv i64 = Some (character_count bytes) ->
    storage_view model Characters w x old -> replace_at old i (Some ch) = map Some s ->
    fntbl_entry client (impl_client_write_equal equal store) -∗
    write_api model runtime owned building store -∗
    stored_sized_spec strings_model runtime owned mode equal -∗
    handle p x old -∗ byte_buffer q bytes -∗ runtime w None -∗
    WP write_equal client p iv cv q nv {{ write_equal_result p q x old i ch bytes w }}.
  Proof.
    iIntros (Hi Hch Hn Hview Hfull) "Hfn #Hwrite #Hequal Hp Hq Hw".
    iApply (wp_write_equal _ _ _ _ _ _ _ _ _ _ _ _ Hi Hch Hn with "Hfn").
    iPoseProof ("Hwrite" $! p iv cv x old i ch w with "[//] [//] [//] Hp Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "Hout".
    iDestruct "Hout" as (out Hv data after Hwrite) "[Hp Hw]".
    destruct out as [[]|err].
    - have [Hdata _] := written model _ _ _ _ _ _ _ Hwrite.
      rewrite Hfull in Hdata. subst data.
      have Hs := proj2 (proj1 Hwrite) s eq_refl.
      iEval (rewrite /handle initialized) in "Hp".
      iLeft. iSplit; first done.
      iPoseProof ("Hequal" $! p q nv x s bytes after with "[//] [$Hp] Hq Hw")
        as "Hrun"; first done.
      iApply (wp_wand with "Hrun"). iIntros (r) "Hout".
      iDestruct "Hout" as (n Hr) "(Hp & Hq & -> & Hw)".
      iFrame "Hq". iRight. iExists s, after. by iFrame.
    - have Hdata : data = old.
      { destruct Hwrite as [_ H]. destruct (write_error _ _ _ _ _ _) in H;
          [exact (proj2 H)|by destruct H]. }
      subst data. iRight. iSplit; first done.
      iFrame "Hq". iLeft. iExists err, after. by iFrame.
  Qed.
End API.
