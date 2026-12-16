From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Modules ImportCache CacheAccess.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.Examples.ImportCache Require Import Rechecked.

Section Callbacks.
  Context `{!refinedcG Σ} {W O P E : Type}.
  Variable m : cache W O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable exception_type : W -> E -> loc.
  Variable client get drop probe p : loc.
  Local Notation release := (release_value (module_ops m)).
  Local Notation services :=
    (status_services m runtime receiver owned exception_type client get drop probe).
  Variable name old spec flag : O.
  Variable w read first got_spec got_flag : W.
  Hypothesis Hobj : old ≠ none_value (module_ops m).
  Hypothesis Hlookup : effect_at (probe_at m w (table m w) name) w (Returned (Some old)) read.
  Hypothesis Htable : ∀ after, release (table m w) None read after ↔ after = first.
  Hypothesis Hspec : effect_at (spec_lookup m old) first (Returned (Some spec)) got_spec.
  Hypothesis Hflag : effect_at (flag_lookup m spec) got_spec (Returned (Some flag)) got_flag.
  Let Hfirst := find_at m name w _ _ _ Hlookup Htable.

  (* The failing truth test leaves its exception pending during both
     inner releases and release of the original cached object. *)
  Theorem wp_failed_truth e failed inner outer :
    effect_at (truth m flag) got_flag (Raised e) failed ->
    (∀ after, release flag (Some e) failed after ↔ after = inner) ->
    (∀ after, release spec (Some e) inner after ↔ after = outer) ->
    services -∗ receiver p name -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p name ∗ ⌜val_to_Z v i32 = Some (-1)⌝ ∗
      ∃ released after, ⌜release old (Some e) outer released ∧ trim m e released after⌝ ∗
        runtime after (Some e) }}.
  Proof.
    intros Htruth Hv Hs. apply (wp_failed_init _ _ _ _ _ _ _ _ _ p _ _ _ _ Hobj Hfirst).
    apply abort_at. exact (truth_at m old spec flag _ _ _ _ _ _ _ Hspec Hflag Htruth Hv Hs).
  Qed.

  Variable tested inner outer : W.
  Hypothesis Htruth : effect_at (truth m flag) got_flag (Returned true) tested.
  Hypothesis Hv : ∀ after, release flag None tested after ↔ after = inner.
  Hypothesis Hs : ∀ after, release spec None inner after ↔ after = outer.
  Let Hinit := truth_at m old spec flag _ _ _ _ _ _ _ Hspec Hflag Htruth Hv Hs.

  Theorem wp_failed_wait e failed :
    effect_at (wait m name) outer (Raised e) failed ->
    services -∗ receiver p name -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p name ∗ ⌜val_to_Z v i32 = Some (-1)⌝ ∗
      ∃ released after, ⌜release old (Some e) failed released ∧ trim m e released after⌝ ∗
        runtime after (Some e) }}.
  Proof.
    intros Hwait. apply (wp_failed_init _ _ _ _ _ _ _ _ _ p _ _ _ _ Hobj Hfirst).
    exact (waiter_failed_at _ _ _ _ _ _ _ Hinit Hwait).
  Qed.

  (* A waiter can return an object whose last release changes the
     mapping. Only a lookup in the resulting world determines status. *)
  Theorem wp_wait_replaced waiter called ready fresh got seen :
    fresh ≠ old ->
    effect_at (wait m name) outer (Returned waiter) called ->
    (∀ after, release waiter None called after ↔ after = ready) ->
    effect_at (probe_at m ready (table m ready) name) ready (Returned (Some fresh)) got ->
    (∀ after, release (table m ready) None got after ↔ after = seen) ->
    services -∗ receiver p name -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p name ∗ ⌜val_to_Z v i32 = Some 0⌝ ∗
      ∃ mid after, ⌜release fresh None seen mid ∧ release old None mid after⌝ ∗
        runtime after None }}.
  Proof.
    intros Hne Hwait Hd Hagain Hr.
    exact (wp_replaced _ _ _ _ _ _ _ _ _ p _ _ _ _ Hobj Hfirst ready seen fresh Hne
      (waited_at _ _ _ _ _ _ _ _ Hinit Hwait Hd) (find_at _ _ _ _ _ _ Hagain Hr)).
  Qed.
End Callbacks.
