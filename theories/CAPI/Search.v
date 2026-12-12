From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Search.
From SnakeEyes.CAPI Require Import Binary.

Definition search_type op :=
  match op with Contains => i32 | Count | FirstIndex => ssize_t end.

Section Search.
  Context `{!refinedcG Σ}.
  Context {World Object Cursor Exception : Type}.
  Variable model : search_model World Object Cursor Exception.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver : loc -> Object -> iProp Σ.

  Definition search_post op p q seq needle w v : iProp Σ :=
    (receiver p seq ∗ receiver q needle ∗ ∃ out after,
      ⌜search_call (max_int ssize_t) model op seq needle w out after⌝ ∗
      let '(r, err) := encode_result id (-1) out in
      ⌜val_to_Z v (search_type op) = Some r⌝ ∗ runtime after err)%I.

  Definition search_spec op (api : loc) : iProp Σ :=
    (□ ∀ p q seq needle w, receiver p seq -∗ receiver q needle -∗ runtime w None -∗
       WP call_pair api p q {{ search_post op p q seq needle w }})%I.

  Lemma wp_search_result op api p q seq needle w :
    search_spec op api -∗ receiver p seq -∗ receiver q needle -∗ runtime w None -∗
    WP call_pair api p q {{ v, receiver p seq ∗ receiver q needle ∗ ∃ r err after,
      ⌜val_to_Z v (search_type op) = Some r⌝ ∗
      ⌜(search_bound (max_int ssize_t) op r /\ err = None) \/
        (r = -1 /\ exists e, err = Some e)⌝ ∗ runtime after err }}.
  Proof.
    iIntros "#Hapi Hp Hq Hw".
    iApply (wp_wand with "(Hapi Hp Hq Hw)"). iIntros (v) "($ & $ & Hpost)".
    iDestruct "Hpost" as (out after Hcall) "Hresult".
    have Hmax : 0 <= max_int ssize_t by done.
    pose proof (search_result Hmax Hcall) as Hbound.
    destruct out as [r|e]; iDestruct "Hresult" as "[Hr Hw]".
    - iExists r, None, after. iFrame. by auto.
    - iExists (-1), (Some e), after. iFrame. iPureIntro. eauto.
  Qed.
End Search.
