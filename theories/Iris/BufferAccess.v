From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result BufferLayout BufferExports BufferAccess.
From SnakeEyes.Iris Require Import Contract.
From iris.base_logic.lib Require Import ghost_map.
From SnakeEyes.Iris Require Import Ownership BufferExports.
Local Open Scope Z_scope.

Section Contracts.
  Context {Σ : gFunctors} {W O B K T E H P N : Type}.
  Variable m : access_model W O B K T E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable integer : N -> Z -> Prop.
  Variable space cleared : P -> iProp Σ.
  Variable fields : P -> issued T O B -> iProp Σ.
  Variable ticket : T -> export_view O B -> iProp Σ.

  (* The original handle, the exporter root and the byte permissions
     have separate lifetimes. The first two can refer to different objects. *)
  Definition active p (i : issued T O B) : iProp Σ :=
    (fields p i ∗ ticket (ticket_id i) (registration i))%I.

  Definition acquisition_post p x flags w (out : api_result (issued T O B) E) : iProp Σ :=
    (∃ after, ⌜acquire m x flags w out after⌝ ∗ runtime after (pending_error out) ∗
        match out with Returned i => active p i | Raised _ => space p end)%I.

  Definition acquire_spec (entry : binding Σ (H * P * N) (api_result (issued T O B) E)) :=
    (□ ∀ h p v x flags w, ⌜integer v flags⌝ -∗ receiver h x -∗ space p -∗
       runtime w None -∗ run entry (h,p,v) (λ out, receiver h x ∗ acquisition_post p x flags w out))%I.

  Definition release_spec (entry : binding Σ P unit) :=
    (□ ∀ p i w err, active p i -∗ runtime w err -∗ run entry p (λ _,
       cleared p ∗ ∃ after, ⌜release m i err w after⌝ ∗ runtime after err))%I.

  Lemma acquire_simple entry h p v x w :
    integer v 0 ->
    acquire_spec entry -∗ receiver h x -∗ space p -∗ runtime w None -∗
    run entry (h,p,v) (λ out, receiver h x ∗ acquisition_post p x 0 w out ∗
      ⌜match out with
       | Returned i => contiguous c_order (layout (contents i)) = true
       | Raised _ => True end⌝)%I.
  Proof.
    iIntros (Hv) "#Hentry Hh Hp Hw".
    iPoseProof ("Hentry" $! h p v x 0 w with "[//] Hh Hp Hw") as "Hrun".
    iApply (run_wand with "Hrun"). iIntros (out) "[$ Hpost]".
    iDestruct "Hpost" as (after Hget) "Hr".
    iSplitL; [iExists after; by iFrame|]. iPureIntro.
    destruct out; last done. eapply simple_contiguous; eassumption.
  Qed.

  Variable optional : H -> option O -> iProp Σ.
  Variable data : P -> B -> Prop.
  Variable count : N -> Z -> Prop.
  Variable boolean : N -> bool -> Prop.
  Variable filled : P -> H -> option O -> buffer B -> iProp Σ.

  (* FillInfo initializes a description and takes an optional reference.
     The exporter still needs to account for its own registration and
     release protocol before a consumer can obtain [active]. *)
  Definition fill_spec (entry : binding Σ (P * H * P * N * N * N) (api_result unit E)) :=
    (□ ∀ p h q len ro flags obj base n readonly request w,
       ⌜data q base ∧ count len n ∧ 0 <= n ∧ boolean ro readonly ∧ integer flags request⌝ -∗
       optional h obj -∗ space p -∗ runtime w None -∗
       run entry (p,h,q,len,ro,flags) (λ out, optional h obj ∗ ∃ after,
         ⌜fill_info (buffer_failure m) readonly request w out after⌝ ∗
         runtime after (pending_error out) ∗
         match out with
         | Returned _ => filled p h obj (byte_buffer base n readonly request)
         | Raised _ => space p
         end))%I.
End Contracts.

(* Instantiate the ticket with the established object-graph model. *)
Section Lifetime.
  Context {B P O : Type}
    `{Countable T, Countable O, !objectsG Σ O,
      !ghost_mapG Σ T (export_view O B)}.
  Variable fields : P -> issued T O B -> iProp Σ.

  Lemma active_registered γ κ table p i :
    BufferExports.export_table κ table -∗
    active fields (BufferExports.export_ticket γ κ) p i -∗
    ⌜table !! ticket_id i = Some (registration i) ∧ has_export table (provider i)⌝.
  Proof.
    iIntros "Hm [_ Hticket]".
    iDestruct (BufferExports.ticket_registered with "Hm Hticket") as %Hrow.
    iPureIntro. split; first done. by exists (ticket_id i), (registration i).
  Qed.

  Lemma independent_releases γ κ p q i j :
    active fields (BufferExports.export_ticket γ κ) p i -∗
    active fields (BufferExports.export_ticket γ κ) q j -∗ ⌜ticket_id i ≠ ticket_id j⌝.
  Proof.
    iIntros "[_ Ha] [_ Hb]". iApply (BufferExports.tickets_distinct with "Ha Hb").
  Qed.
End Lifetime.
