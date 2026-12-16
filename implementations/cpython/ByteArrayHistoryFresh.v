From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects BufferExports Memory.
From SnakeEyes.Iris Require Import Ownership ReuseInput.
From SnakeEyes.CPython Require Import Identity CountWord ReleaseCounts CountedIdentity
  ByteArrayHeap ByteArrayAcquire ByteArrayNewHeader ByteArrayRuntime ByteArrayConcatChoices
  ByteArrayConcatModel ByteArrayConcatPrivate.

Local Open Scope Z_scope.

(* A newly owned header lies outside every live row. This uses the full
   upper word, including on rows with a shared immortal low count. *)
Lemma separate_fresh_header `{Countable Id, !refinedcG Σ} (ptr : Id -> loc) w p :
  upper_words ptr w -∗ upper_half p -∗ ⌜∀ x, live w x -> p.2 ≠ (ptr x).2⌝.
Proof.
  iIntros "Hrows Hnew". rewrite bi.pure_forall. iIntros (x). rewrite bi.pure_impl.
  iIntros ([o Ho]).
  iDestruct (big_sepM_lookup _ _ _ _ Ho with "Hrows") as "Hcell".
  iPoseProof (upper_occupied with "Hcell") as "Hold".
  iPoseProof (upper_occupied with "Hnew") as "Hnew".
  iDestruct (occupied_separate with "Hnew Hold") as %Hne.
  change (p.2 + 4 ≠ (ptr x).2 + 4) in Hne. iPureIntro. congruence.
Qed.

Section Private.
  Context `{!refinedcG Σ, !ghost_mapG Σ nat (list byte)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Lemma ac_test_private η u : ⊢ owned_test (ac_private token η u) wp_if_precond.
  Proof.
    iIntros "!>" (p obj) "Hnew". destruct obj as [a|i]; first by iExFalso.
    iAssert (loc_in_bounds p 0) as "#Hb".
    { iDestruct "Hnew" as (bs) "(_ & (_ & _ & [#Hbound _] & _) & _)".
      iApply (loc_in_bounds_shorten with "Hbound"). lia. }
    iFrame "Hnew". by iApply wp_if_precond_alloc.
  Qed.

  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ loc (export_view Id loc)}.
  Variable d : bytearray_description Id.
  Variable γ : object_names.
  Variable κ : gname.
  Variable ptr : Id -> loc.
  Variable outside : Objects.object_heap Id -> Id -> nat.
  Variable f : array_get_link.

  Lemma ac_result_apart e proxy h x old xs rows u p :
    ac_target d γ κ ptr outside f e proxy h x old xs rows -∗ array_owned token u p -∗
    ⌜p.2 ≠ h.2 ∧ ∀ y, live rows y -> p.2 ≠ (ptr y).2⌝.
  Proof.
    iIntros "((Hh & _) & Hw & _) (_ & _ & _ & _ & Hhi)".
    iDestruct (known_array with "Hh Hw") as %(-> & _ & Hlive).
    iDestruct "Hw" as (roots) "(_ & _ & Hupper & _)".
    iDestruct (separate_fresh_header with "Hupper Hhi") as %Hsep.
    iPureIntro. split; [apply Hsep|]; done.
  Qed.
End Private.
