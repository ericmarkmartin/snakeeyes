From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text ParseUnits ParseEncoded.
From SnakeEyes.Iris Require Import Contract ParseUnits.

Section Encoded.
  Context {Σ : gFunctors} {W O E H D : Type}.
  Variable m : encoding_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable temporary : O -> text -> iProp Σ.
  Variable tag : D -> format.
  Variable cells : D -> cell_state write -> iProp Σ.

  Definition slot a d s := (⌜a = tag d⌝ ∗ cells d s)%I.
  Local Notation mode := (λ d, target (tag d)).

  Variable obtain : binding Σ (D * H) (api_result (O * text) E).
  Variable copy : binding Σ (D * O * text) transfer.
  Variable drop : binding Σ O unit.
  Variable error : binding Σ (H * issue) E.
  Variable undo : binding Σ D unit.

  (* The temporary owns either a fresh encoder result or an extra
     reference to the bytes/bytearray input. It protects the data until
     after the store, including an implicit trailing zero. *)
  Definition obtain_spec :=
    (□ ∀ d h x w, cells d Unchanged -∗ receiver h x -∗ runtime w None -∗
      run obtain (d,h) (λ r, ∃ after, ⌜prepare m (tag d) x w r after⌝ ∗
        receiver h x ∗ runtime after (pending r) ∗
        match r with
        | Returned (tmp,data) => temporary tmp data ∗ cells d Unchanged
        | Raised _ => cells d Refused
        end))%I.

  Definition copy_spec :=
    (□ ∀ d tmp data w, ⌜(needed data <= limit m)%Z⌝ -∗
      temporary tmp data -∗ cells d Unchanged -∗ runtime w None -∗
      run copy (d,tmp,data) (λ t, ⌜store m (mode d) data w t⌝ ∗
        temporary tmp data ∗ cells d (written data t) ∗ runtime w None))%I.

  Definition drop_spec :=
    (□ ∀ tmp data w, temporary tmp data -∗ runtime w None -∗ run drop tmp (λ _,
      ∃ after, ⌜release m tmp w after⌝ ∗ runtime after None))%I.

  Definition error_spec :=
    (□ ∀ h x why w, receiver h x -∗ runtime w None -∗ run error (h,why) (λ e,
      ∃ after, ⌜raise m why x w e after⌝ ∗ receiver h x ∗ runtime after (Some e)))%I.

  (* Only a freshly allocated output needs PyMem_Free and a NULL store.
     Deallocation and the store leave the Python state framed. *)
  Definition undo_spec :=
    (□ ∀ d data, ⌜ParseEncoded.fresh (mode d) = true⌝ -∗ cells d (Stored (Placed data)) -∗
       run undo d (λ _, cells d (Disposed (Placed data))))%I.

  Definition visit : binding Σ (D * H) (unit_result write E).
  Proof.
    refine {| run := λ a Φ, run obtain a (λ r,
      match r with
      | Raised e => Φ (failed None e)
      | Returned (tmp,data) => run copy (a.1,tmp,data) (λ t, run drop tmp (λ _,
          match t with
          | Done => Φ (successful (mode a.1) data)
          | Error partial why => run error (a.2,why) (λ e, Φ (failed partial e))
          end))
      end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros ([[tmp data]|e]) "H"; last by iApply "Hk".
    iApply (run_wand with "H"). iIntros (t) "H".
    iApply (run_wand with "H"). iIntros (_) "H". destruct t; first by iApply "Hk".
    iApply (run_wand with "H"). iIntros (e) "H". by iApply "Hk".
  Defined.

  Lemma stored_receipt d data :
    undo_spec -∗ cells d (Stored (Placed data)) -∗
    receipt (encoded m) runtime slot undo (tag d) d (Wrote (Placed data) (ParseEncoded.fresh (mode d))).
  Proof.
    iIntros "#Hundo Hd". rewrite /receipt. iSplitL "Hd"; first by iFrame.
    destruct (ParseEncoded.fresh (mode d)) eqn:Hnew; last done.
    iIntros (e w) "[_ Hd] Hw". iPoseProof ("Hundo" $! d data with "[//] Hd") as "H".
    iApply (run_wand with "H"). iIntros (_) "Hd". iExists w. iFrame.
    iSplit; last done. iPureIntro. split; first done. split; last done. by exists data.
  Qed.

  Theorem implement_visit :
    obtain_spec -∗ copy_spec -∗ drop_spec -∗ error_spec -∗ undo_spec -∗
    visit_spec (encoded m) runtime receiver slot visit undo.
  Proof.
    iIntros "#Hobtain #Hcopy #Hdrop #Herror #Hundo !>" (d h a x w) "[-> Hd] Hh Hw".
    iApply (run_wand with "(Hobtain Hd Hh Hw)"). iIntros ([[tmp data]|e]) "H".
    - iDestruct "H" as (mid Hload) "(Hh & Hw & Htmp & Hd)".
      have Hbound := proj2 Hload.
      iApply (run_wand with "(Hcopy [//] Htmp Hd Hw)"). iIntros (t) "(%Hstore & Htmp & Hd & Hw)".
      iApply (run_wand with "(Hdrop Htmp Hw)"). iIntros (_) "H".
      iDestruct "H" as (ready Hdrop) "Hw". destruct t as [|partial why].
      + iExists ready. iFrame "Hh Hw". iSplit; last by iApply (stored_receipt with "Hundo Hd").
        iPureIntro. exists (Returned (tmp,data)),mid. split; first done.
        apply finish_order. by exists Done,ready.
      + iApply (run_wand with "(Herror Hh Hw)"). iIntros (e) "H".
        iDestruct "H" as (after Herror) "[Hh Hw]". iExists after.
        iFrame "Hh Hw". iSplit; last by iFrame.
        iPureIntro. exists (Returned (tmp,data)),mid. split; first done.
        apply finish_order. exists (Error partial why),ready.
        split; first done. split; first done. by exists e.
    - iDestruct "H" as (after Hload) "(Hh & Hw & Hd)". iExists after.
      iFrame "Hh Hw". iSplit; last by iFrame. iPureIntro. by exists (Raised e),after.
  Qed.
End Encoded.
