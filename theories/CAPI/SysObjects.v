From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import SysObjects.
From SnakeEyes.Iris Require Import Contract SysObjects.
From SnakeEyes.CAPI Require Import Unary Binary Binding Reference OptionalObject Status AsciiConversion.

Section System.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable m : system W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  Definition get_entry (api : loc) :=
    projected_binding (Σ:=Σ) (λ p : loc * Qp, call_ptr api p.1) id.

  Definition get_api api := get_spec m runtime name pointer_value live address (get_entry api).

  Definition set_api api :=
    set_spec m runtime name (live_argument receiver)
      (int_binding status_code (λ p, call_pair api p.1.1 p.2)).

  Definition options_api api :=
    options_spec m runtime pointer_value live address (indicator_entry api).

  Definition reset_entry (api : loc) :=
    projected_binding (Σ:=Σ) (λ _ : unit, Call (Val api) []) (λ _, tt).

  Definition reset_api api := reset_spec m runtime (reset_entry api).
  Definition preinit_api preinit api := preinit_spec preinit (reset_entry api).

  Definition held_post p key w err v : iProp Σ :=
    (name p key ∗ ∃ obj after, ⌜get_object m key err w obj after⌝ ∗
      optional_ref owned obj v ∗ runtime after err)%I.

  Lemma wp_retain get promote p key w err :
    get_api get -∗ xnewref_spec runtime owned live address promote -∗
    name p key -∗ runtime w err -∗
    WP call_ptr get p.1 {{ v, WP Call (Val promote) [Val v] {{ held_post p key w err }} }}.
  Proof.
    iIntros "Hget Hpromote Hp Hw".
    iPoseProof (promote_borrow runtime owned live address promote with "Hpromote") as "Hpromote".
    iPoseProof (run_hold m runtime name pointer_value live address owned
      (get_entry get) (promotion_entry promote) p key w err
      with "Hget Hpromote Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iApply (wp_wand with "H"). iIntros (r) "[$ H]".
    iDestruct "H" as (obj after Hstep) "[Href Hw]".
    iExists obj, after. rewrite optional_ref_equiv. by iFrame.
  Qed.

  Lemma wp_retain_options get promote w :
    retained m live w ->
    options_api get -∗ xnewref_spec runtime owned live address promote -∗
    runtime w None -∗
    WP Call (Val get) [] {{ v,
      WP Call (Val promote) [Val v] {{ object_post runtime owned (options m w) }} }}.
  Proof.
    iIntros (Hlive) "Hget Hpromote Hw".
    iPoseProof (promote_borrow runtime owned live address promote with "Hpromote") as "Hpromote".
    iPoseProof (run_hold_options m runtime pointer_value live address owned
      (indicator_entry get) (promotion_entry promote) w Hlive with "Hget Hpromote Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iApply (wp_wand with "H"). iIntros (r) "H". by rewrite object_post_equiv.
  Qed.
End System.
