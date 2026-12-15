From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import GC.
From SnakeEyes.Iris Require Import Contract GC.
From SnakeEyes.CAPI Require Import Binding Status Unary Ssize.

Section Bindings.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable runtime : gc_state W -> option E -> iProp Σ.
  Variable run_cycle : cycle W.

  Definition control_api op (api : loc) :=
    control_spec runtime op (caesium_binding (λ _, Call (Val api) [])
      (λ v b, val_to_Z v i32 = Some (bool_code b))).

  Definition collect_entry (api : loc) : binding Σ unit Z :=
    caesium_binding (λ _, Call (Val api) []) index_value.

  Definition collect_api api := collect_spec runtime run_cycle (collect_entry api).

  Lemma wp_control op api s err :
    control_api op api -∗ runtime s err -∗
    WP Call (Val api) [] {{ v, ⌜val_to_Z v i32 = Some (bool_code (enabled s))⌝ ∗
      runtime (switch op s) err }}.
  Proof.
    iIntros "#Hapi Hs". iApply (wp_wand with "(Hapi Hs)"). iIntros (v) "H".
    iDestruct "H" as (b) "(%Hv & -> & $)". done.
  Qed.

  Lemma wp_collect_idle api s err :
    enabled s = false \/ collecting s = true ->
    collect_api api -∗ runtime s err -∗
    WP Call (Val api) [] {{ v, ⌜index_value v 0⌝ ∗ runtime s err }}.
  Proof.
    iIntros (Hidle) "Hapi Hs".
    iPoseProof (collect_skipped runtime run_cycle (collect_entry api) s err Hidle
      with "Hapi Hs") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (n) "(%Hv & -> & $)". done.
  Qed.

  Variable model : gc_model W O.
  Variable receiver drained : loc -> O -> iProp Σ.
  Variable relinkable : bool -> loc -> O -> iProp Σ.

  Definition observe_api field api :=
    observation_spec runtime model receiver field (caesium_binding (call_ptr api)
      (λ v b, val_to_Z v i32 = Some (bool_code b))).

  Definition tracking_api on api :=
    tracking_spec runtime model relinkable on (projected_binding (call_ptr api) (λ _, tt)).

  Definition delete_api api :=
    deletion_spec runtime model drained (projected_binding (call_ptr api) (λ _, tt)).

  Lemma wp_observe_known field api p x s err participates bits :
    (forall b t, protocol model x s b t -> b = participates /\ t = s) ->
    header model (payload s) x = bits ->
    observe_api field api -∗ receiver p x -∗ runtime s err -∗
    WP call_ptr api p {{ v, ⌜val_to_Z v i32 = Some (bool_code (inspect field participates bits))⌝ ∗
      receiver p x ∗ runtime s err }}.
  Proof.
    iIntros (Hp Hb) "#Hapi Hx Hs". iApply (wp_wand with "(Hapi Hx Hs)").
    iIntros (v) "H". iDestruct "H" as (b Hv) "[$ H]".
    iDestruct "H" as (after Hobs) "Hs".
    destruct (observe_known _ _ _ _ _ _ _ _ Hp Hb Hobs) as [-> ->]. by iFrame.
  Qed.
End Bindings.
