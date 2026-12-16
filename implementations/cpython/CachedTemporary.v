From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Constants.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Unary Binary Reference Constants TemporaryInt.
From SnakeEyes.CPython Require Import IdentityCode Increment ReferenceCounts
  ReleaseCounts CountedIdentity ConstantCounts SaturatedRelease.

Local Open Scope Z_scope.

Section Temporary.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id} {E : Type}.
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable rest : object_heap Id -> option E -> iProp Σ.
  Local Notation runtime := (release_runtime γ ptr outside rest).
  Local Notation saturated := (λ x, low_count (ptr x) (max_int u32)).

  Definition cached_integer x w n v :=
    (⌜val_to_Z v i32 = Some n⌝ ∗ saturated x ∗ runtime w None)%I.

  (* A cache hit grants one logical root. Frame it across an operation
     returning an integer, then consume exactly that root through
     Py_DecRef. Nested uses can hold separate roots to the same object. *)
  Lemma cached_steps x w n invoke drop :
    live w x -> decref_entries drop -∗ saturated x -∗ runtime w None -∗
    (saturated x -∗ runtime w None -∗ WP invoke (ptr x) {{ cached_integer x w n }}) ={⊤}=∗
    integer_steps i32 invoke drop (cached_integer x w n) (val_of_loc (ptr x)).
  Proof.
    iIntros (Hx) "Hdrop Hsat Hw Hcall".
    iAssert (loc_in_bounds (ptr x) 0) as "#Hb".
    { iDestruct "Hsat" as "[#Hb _]". iApply (loc_in_bounds_shorten with "Hb"). lia. }
    iDestruct (loc_in_bounds_ptr_in_range with "Hb") as %[Hmin _].
    rewrite /min_alloc_start in Hmin.
    iPoseProof (retain_live γ ptr outside _ w x None Hx with "Hw") as "Hcount".
    iMod (saturated_retain with "Hsat Hcount") as "[Hsat [[_ Hroot] Hw]]". iModIntro.
    iExists (ptr x). iSplit; first by iPureIntro; apply val_to_of_loc.
    iSplitR; first by iApply wp_if_precond_alloc.
    iRight. iSplit; first by iPureIntro; lia.
    iApply (wp_wand with "(Hcall Hsat Hw)"). iIntros (v) "(%Hv & Hsat & Hw)".
    iSplit; first by iPureIntro; exists n.
    iPoseProof (wp_saturated_release γ ptr outside rest drop w x None
      with "Hdrop Hsat Hroot Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (r) "[$ $]". done.
  Qed.

  Lemma wp_cached_same same x w :
    live w x -> fntbl_entry same impl_Py_Is -∗ saturated x -∗ runtime w None -∗
    WP call_pair same (ptr x) (ptr x) {{ cached_integer x w 1 }}.
  Proof.
    iIntros (Hx) "Hfn Hsat Hw".
    iPoseProof (Identity.wp_Py_Is runtime live (λ _, ptr) same with "[] [] Hfn") as "#Hsame".
    { iIntros "!>" (h err y z Hy Hz) "H".
      iDestruct "H" as (roots) "(_ & _ & Hupper & _)".
      by iApply (separate_headers with "Hupper"). }
    { iIntros "!>" (h err y Hy) "H".
      iDestruct "H" as (roots) "(_ & Hcounts & _)".
      by iApply (counted_alive with "Hcounts"). }
    iAssert (⌜borrowed live (λ _, ptr) w (Some x) (val_of_loc (ptr x))⌝)%I as %Harg.
    { iDestruct "Hsat" as "[#Hb _]".
      iDestruct (loc_in_bounds_ptr_in_range with "Hb") as %[Hmin _].
      rewrite /min_alloc_start in Hmin. iPureIntro. rewrite /borrowed val_to_of_loc.
      repeat split; [done|lia]. }
    iApply (wp_wand with "(Hsame [//] [//] Hw)"). iIntros (v) "[%Hout $]".
    iFrame. destruct Hout as [n [Hv [[_ ->]|[Hbad _]]]]; done.
  Qed.
End Temporary.
