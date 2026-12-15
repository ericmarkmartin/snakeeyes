From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.CAPI Require Import Unary Binary Stack CString Reference.
From SnakeEyes.CPython Require Import ReferenceWrappers.

Section Recursion.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable check : effect W unit E.
  Variable runtime nested : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable entered : iProp Σ.

  (* The inner runtime can track the decremented recursion budget.
     A successful entry produces a token to balance on both exits. *)
  Definition recursion_depth w v : iProp Σ :=
    (∃ n, ⌜val_to_Z v i32 = Some n⌝ ∗
      if bool_decide (n ≠ 0)
      then ∃ e after, ⌜check w (Raised e) after⌝ ∗ runtime after (Some e)
      else ∃ mid, ⌜check w (Returned tt) mid⌝ ∗ entered ∗ nested mid None)%I.

  Definition recursion_enter (api t msg : loc) (context : list Z) : iProp Σ :=
    (□ ∀ w, runtime w None -∗ ∃ q,
      let message := cstring_fraction msg q context in
      message ∗ (message -∗ WP call_pair api t msg {{ recursion_depth w }}))%I.

  Definition recursion_leave (api t : loc) : iProp Σ :=
    (□ ∀ w err, entered -∗ nested w err -∗
      WP call_ptr api t {{ _, runtime w err }})%I.

  (* No C operation may inspect or alter the result while leaving
     recursion. In particular both supported NULL encodings survive. *)
  Lemma wps_recursive_return blocks api t saved thread out after v Φ :
    has_layout_loc thread void* ->
    recursion_leave api t -∗ entered -∗
    new_ref_result nested owned out after v -∗
    saved ↦|void*| -∗ thread ↦ val_of_loc t -∗
    (saved ↦|void*| -∗ thread ↦|void*| -∗
       new_ref_result runtime owned out after v -∗ Φ v) -∗
    WPs (Val saved <-{PtrOp} Val v;
         expr: (Call (Val api) [@{expr} use{PtrOp} (Val thread) ]);
         Return (use{PtrOp} (Val saved))) {{ blocks, Φ }}.
  Proof.
    iIntros (Ht) "#Hleave Hentered Hnew Hr Ht Hnext".
    iAssert (∃ r, ⌜val_to_loc v = Some r⌝ ∗
      nested after (pending out) ∗
      (runtime after (pending out) -∗ new_ref_result runtime owned out after v))%I
      with "[Hnew]" as (r Hv) "[Hw Hrestore]".
    { destruct out as [z|e].
      - iDestruct "Hnew" as "[Href Hw]". iDestruct "Href" as (r [Hv Hnz]) "Hz".
        iExists r. iSplit; first done. iFrame. iIntros "$". iExists r. by iFrame.
      - iDestruct "Hnew" as "[%Hv Hw]". iExists NULL_loc. iSplit; first done.
        iFrame. by iIntros "$". }
    iApply (wps_store _ _ _ PtrOp with "Hr"); first exact (val_to_loc_length _ (ex_intro _ _ Hv)).
    iIntros (Hr) "Hr". wps_bind.
    iApply (wp_call_pointer _ _ _ _ Ht with "Ht"). iIntros "Ht".
    iApply (wp_wand with "(Hleave Hentered Hw)"). iIntros (u) "Hw".
    iApply wps_exprs. iApply step_fupd_intro; first done. iModIntro.
    wps_bind. iApply (wp_reference_load _ _ _ _ Hr Hv with "Hr"). iIntros "Hr".
    iPoseProof (forget_reference _ _ _ Hr Hv with "Hr") as "Hr".
    iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht".
    iApply wps_return. by iApply ("Hnext" with "Hr Ht (Hrestore Hw)").
  Qed.
End Recursion.
