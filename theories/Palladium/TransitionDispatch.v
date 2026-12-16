From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Dispatch.
From SnakeEyes.Iris Require Import Contract Publication.
From SnakeEyes.Palladium Require Import Language Execution Binding.

(* Readiness is local to the actually selected entry and starting
   world. The successor relation includes nested effects, including
   any change to the next slot selected on the same object. *)
Section Dispatch.
  Context {W Id A Slot : Type} `{!ghost_varG Σ (machine_state W Id)}.
  Variable runtime : W -> option Id -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable lookup : W -> Id -> option Slot.
  Implicit Types action : Id -> effect W A Id.

  Definition supports_at action x w :=
    (hold x -∗ runtime w None -∗ ⌜enabled action x w⌝ ∗
      (∀ r after, ⌜action x w r after⌝ ==∗ hold x ∗ runtime after (pending r)))%I.

  Definition transition_selected choice action :=
    ∀ δ, ⊢ selected_spec (physical δ runtime) (logical_handle hold) lookup choice action
      (transition_binding δ action).

  Lemma selected_update choice action x w :
    transition_selected choice action ->
    lookup w x = choice ->
    hold x -∗ runtime w None ==∗ ⌜enabled action x w⌝ ∗
      (∀ r after, ⌜action x w r after⌝ ==∗ hold x ∗ runtime after (pending r)).
  Proof.
    iIntros (Hselected Hlookup) "Hx Hw".
    iMod (ghost_var_alloc (w,(None : option Id))) as (δ) "[Ht Hu]".
    iPoseProof (Hselected δ) as "#Hselected".
    iDestruct ("Hselected" $! x x w with "[//] [$Hx //] [$Hu $Hw]")
      as (initial) "(Hu & %Hen & Hrun)".
    iDestruct (ghost_var_agree with "Ht Hu") as %[= <-].
    iModIntro. iSplit; first done. iIntros (r after Hr).
    iMod (ghost_var_update_halves (after,pending r) with "Ht Hu") as "[Ht Hu]".
    iMod ("Hrun" $! r after with "[//] Hu") as (final) "(_ & [_ Hx] & Hu & Hw)".
    iDestruct (ghost_var_agree with "Ht Hu") as %[= <-]. by iFrame.
  Qed.

  Theorem selected_iff choice action :
    transition_selected choice action <->
    ∀ x w, lookup w x = choice -> ⊢ supports_at action x w.
  Proof.
    split.
    - intros Hselected x w Hlookup. iIntros "Hx Hw".
      iAssert ⌜enabled action x w⌝%I as %Hen.
      { iApply bupd_elim.
        iMod (selected_update _ _ _ _ Hselected Hlookup with "Hx Hw") as "[$ _]". done. }
      iSplit; first done. iIntros (r after Hr).
      iMod (selected_update _ _ _ _ Hselected Hlookup with "Hx Hw") as "[_ H]".
      by iApply ("H" with "[]").
    - intros H δ. iIntros "!>" (p x w Hlookup) "[-> Hx] [Ht Hw]".
      iDestruct (H x w Hlookup with "Hx Hw") as "[%Hen Hstep]".
      iExists w. iFrame "Ht". iSplit; first done. iIntros (r after Hr) "Ht".
      iMod ("Hstep" $! r after with "[//]") as "[Hx Hw]".
      iModIntro. iExists after. by iFrame.
  Qed.

  Lemma supports_at_equivalent action other x w :
    (∀ r t, action x w r t <-> other x w r t) ->
    supports_at action x w -∗ supports_at other x w.
  Proof.
    iIntros (Heq) "H Hx Hw". iDestruct ("H" with "Hx Hw") as "[%Hen Hnext]".
    iSplit.
    - iPureIntro. destruct Hen as (r & t & Hr). exists r, t. by apply Heq.
    - iIntros (r t Hr). iApply "Hnext". by iPureIntro; apply Heq.
  Qed.

  Variable missing : Id -> W -> Id -> W -> Prop.
  Variable invoke : Slot -> Id -> effect W A Id.
  Local Notation run_slot := (slot_call lookup missing invoke).
  Local Notation fallback := (missing_action (R:=A) missing).

  (* Each handler may assume its selection condition at entry. No
     stability assumption about a future lookup is needed. *)
  Theorem dispatch_transition :
    (∀ s, transition_selected (Some s) (invoke s)) ->
    transition_selected None fallback ->
    ⊢ supports_action run_slot runtime hold.
  Proof.
    intros Hselected Hfallback. iIntros "!>" (x w) "Hx Hw".
    destruct (lookup w x) as [s|] eqn:Hlookup.
    - iApply (supports_at_equivalent (invoke s) run_slot x w with "[] Hx Hw").
      + intros r t. split; [by apply (Dispatch _ _ _ _ _ s)|by apply (known_slot Hlookup)].
      + iApply (proj1 (selected_iff _ _) (Hselected s) x w Hlookup).
    - iApply (supports_at_equivalent fallback run_slot x w with "[] Hx Hw").
      + intros r t. split; last by apply (missing_slot Hlookup).
        intros (e & -> & He). by apply Missing.
      + iApply (proj1 (selected_iff _ _) Hfallback x w Hlookup).
  Qed.
End Dispatch.
