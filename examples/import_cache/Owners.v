From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_map.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Weakrefs WeakStorage
  ImportCache CacheRelease CacheWeakReplay.
From SnakeEyes.Iris Require Import Ownership WeakStorage CacheOwners.
From SnakeEyes.CAPI Require Import Unary Reference.
From SnakeEyes.Examples.ImportCache Require Import Proof Borrowed.

Section Client.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_mapG Σ nat (weak_link nat)}.
  Context {P : Type}.
  Variable m : cache (weak_world nat) nat P nat.
  Variable runtime : weak_world nat -> option nat -> iProp Σ.
  Variable receiver owned : loc -> nat -> iProp Σ.
  Variable address exception_type : weak_world nat -> nat -> loc.
  Variable client get check add promote : loc.
  Local Notation alive := (λ (w : weak_world nat) x, live (weak_heap w) x).

  (* The C run may allocate a fresh weakref. The independent graph
     execution reuses the observer's weakref. Both select the same
     outcome and agree on the target immediately after the API call.
     Only the graph execution then drops the client result. *)
  Theorem wp_owners ptr keep start missed :
    weak_ops m = stored_weak hooks ->
    follows (dies keep) m ->
    (∀ w e done, unretained m w e done ↔ e = 4 ∧ done = w) ->
    effect_at (get_module m key) start (Returned None) missed ->
    effect_at (add_ref m key) missed (Returned 1) written ->
    services m runtime receiver owned alive address exception_type client get check add promote -∗
    receiver ptr key -∗ runtime start None -∗
    WP call_ptr client ptr {{ v, receiver ptr key ∗
      (∃ done, ⌜weak_target (weak_heap done) 1 = target keep⌝ ∗
        new_ref_result runtime owned (outcome keep) done v) ∗
      ∃ γ κ, weak_store γ κ gone observers ∗ root γ key ∗ root γ 2 ∗ retired γ 1 ∗
        ⌜borrow_module m 1 written (outcome keep) (after keep) ∧
          read_weak (stored_weak hooks) AcquireTarget 2 gone (Returned None) gone⌝ }}.
  Proof.
    iIntros (Hweak Hdrop Herr Hget Hadd) "(Hf & Hg & Hc & Ha & Hp & Ht & Hi) Hkey Hw".
    iMod (CacheOwners.run keep) as (γ κ) "(Hstore & Hname & Hwatch & #Hdead & %Hobs)".
    destruct Hobs as [Hlock Hgone].
    iPoseProof (wp_get_or_add m runtime receiver owned alive address exception_type
      client get check add promote ptr key start with "Hf Hg Hc Ha Hp Ht Hi Hkey Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out done Hrun) "H".
    apply (fallback_at _ _ _ _ _ _ Hget) in Hrun.
    rewrite /add_module (chain_at _ _ _ _ _ Hadd) in Hrun.
    apply (borrow_result m keep Hweak Hdrop Herr) in Hrun as [-> Htarget].
    iSplitL "H".
    - iExists done. by iFrame.
    - iExists γ, κ. iFrame "Hstore Hname Hwatch Hdead". iPureIntro. split; last done.
      exact (borrow_execution m keep Hweak Hdrop Herr Hlock).
  Qed.
End Client.
