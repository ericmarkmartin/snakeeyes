From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Ternary.
From SnakeEyes.CPython Require Import CapsuleCheck CapsuleRead CapsuleObserve CapsuleWrite.
From SnakeEyes.Examples.Construction Require Import Setup.

Local Open Scope string_scope.

Section Install.
  Context `{!refinedcG Σ}.
  Variable e : capsule_service.

  Definition capsule_setters setctx arm : iProp Σ :=
    (capsule_checks e ∗ ∃ msgctx msgarm,
      fntbl_entry setctx (cap_setter CapContext msgctx (cap_check e)) ∗
      fntbl_entry arm (cap_setter CapDestructor msgarm (cap_check e)))%I.

  (* Keep the fields through the first fill. A hole has no previous
     occupant that could re-enter and change them. The callback address
     is written only once the tuple owns the capsule. *)
  Lemma wp_install_setters setctx arm retain fill observer p q cell r
      (P : iProp Σ) (Φ : val -> iProp Σ) :
    capsule_setters setctx arm -∗
    observation_data OwnCapsule e r p NULL_loc -∗
    cap_word OwnCapsule r "destructor" NULL_loc -∗
    WP call_three fill p (i2v 0 i64) r {{ v, ⌜v = i2v 0 i32⌝ ∗ P }} -∗
    (P -∗ observation_data OwnCapsule e r p cell -∗
      cap_word OwnCapsule r "destructor" observer -∗ observe_replace retain fill p q Φ) -∗
    observe_install setctx arm retain fill observer p q cell r Φ.
  Proof.
    iIntros "[#Hchecks Hset] (Hlegal & Hctx & Hname) Hcb Hfill Hnext".
    iDestruct "Hset" as (msgctx msgarm) "[Hset Harm]".
    iPoseProof (wp_cap_setter _ _ _ CapContext _ _ _ _ cell
      with "Hset Hchecks Hlegal Hctx") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(-> & Hlegal & Hctx)". iSplit; first done.
    iApply (wp_wand with "Hfill"). iIntros (s) "[-> HP]". iSplit; first done.
    iPoseProof (wp_cap_setter _ _ _ CapDestructor _ _ _ _ observer
      with "Harm Hchecks Hlegal Hcb") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(-> & Hlegal & Hcb)". iSplit; first done.
    by iApply ("Hnext" with "HP [$Hlegal $Hctx $Hname] Hcb").
  Qed.
End Install.
