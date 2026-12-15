From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Length.
From SnakeEyes.Iris Require Import ReuseInput.
From SnakeEyes.CAPI Require Import Indexed Unary Size TemporaryInt Reference.
From SnakeEyes.Examples.ListPop Require Import Code Caller.

(* The first client transfers a single owned result. The length call
   borrows it, then Py_DecRef consumes it under the resulting indicator.
   No condition ties the returned identity to the original receiver. *)
Section UseResult.
  Context `{!refinedcG Σ} {W O E Slot : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable lookup : W -> O -> option Slot.
  Variable missing : O -> W -> E -> W -> Prop.
  Variable invoke : Slot -> O -> effect W (length_value (max_int ssize_t)) E.
  Variable first : effect W O E.
  Variable w : W.

  (* An implementation can supply a slot proof just for identities and
     worlds reachable after a successful first call. *)
  Definition measure_on (measure : loc) : iProp Σ :=
    (∀ h y mid, ⌜first w (Returned y) mid⌝ -∗ owned h y -∗ runtime mid None -∗
      WP call_ptr measure h {{ size_post lookup missing invoke runtime owned h y mid }})%I.

  Lemma measure_any measure :
    size_spec lookup missing invoke runtime owned measure -∗ measure_on measure.
  Proof. iIntros "#H" (h y mid) "_". by iApply "H". Qed.

  Definition measured_effect :=
    Effects.chain first (λ y, cleanup release y (length_call (max_int ssize_t) lookup missing invoke y)).

  Definition measured_post v : iProp Σ :=
    (∃ out after, ⌜size_encoding v out⌝ ∗ ⌜measured_effect w out after⌝ ∗
      runtime after (Effects.pending out))%I.

  (* The caller releases only a successfully returned identity. An
     implementation may prove that this path never reaches a finalizer. *)
  Definition release_on (dec : loc) : iProp Σ :=
    (∀ h y mid after err, ⌜first w (Returned y) mid⌝ -∗ ⌜h.2 ≠ 0⌝ -∗
      owned h y -∗ runtime after err -∗
      WP call_ptr dec h {{ _, ∃ last, ⌜release y err after last⌝ ∗ runtime last err }})%I.

  Lemma release_any dec :
    decref_spec runtime owned release dec -∗ release_on dec.
  Proof.
    iIntros "#H" (h y mid after err _ Hnz) "Hy Hw".
    iApply ("H" $! (val_of_loc h) (Some y) after err with "[Hy] Hw").
    iExists h. iFrame. iPureIntro. split; [apply val_to_of_loc|done].
  Qed.

  Lemma wp_use_result_on client pop measure dec p iv n (R : iProp Σ) :
    val_to_Z iv ssize_t = Some n ->
    fntbl_entry client (impl_client_list_pop_length measure dec pop) -∗
    measure_on measure -∗ release_on dec -∗
    owned_test owned wp_if_precond -∗
    WP call_index pop p iv {{ v, R ∗ object_post runtime owned (first w) v }} -∗
    WP call_index client p iv {{ v, R ∗ measured_post v }}.
  Proof.
    iIntros (Hi) "Hfn Hmeasure Hdec #Htest Hpop".
    iApply (wp_pop_measure client pop measure dec p iv n _ Hi with "Hfn").
    iApply (wp_wand with "Hpop"). iIntros (z) "[HR H]".
    iDestruct "H" as (r mid Hfirst) "H". destruct r as [y|e].
    - iDestruct "H" as "[Howned Hw]". iDestruct "Howned" as (h [Hz Hnz]) "Hy".
      iDestruct ("Htest" with "Hy") as "[Hcond Hy]".
      iExists h. iFrame "Hcond". iSplit; first done. iRight. iSplit; first done.
      iPoseProof ("Hmeasure" $! h y mid with "[//] Hy Hw") as "H".
      iApply (wp_wand with "H"). iIntros (v) "H".
      iDestruct "H" as (k err observed Hv [out [Hcall Hencode]]) "[Hy Hw]".
      iSplit; first by iPureIntro; exists k.
      iPoseProof ("Hdec" $! h y mid observed err with "[//] [//] Hy Hw") as "H".
      iApply (wp_wand with "H"). iIntros (_) "H". iDestruct "H" as (after Hdrop) "Hw".
      have Herr : err = Effects.pending out by destruct out; inversion Hencode.
      iFrame "HR". iExists out, after. rewrite -Herr. iFrame "Hw".
      iSplit; first by rewrite /size_encoding Hencode.
      iPureIntro. exists (Returned y), mid. split; first done. exists observed. by rewrite -Herr.
    - iDestruct "H" as "[%Hz Hw]". iExists NULL_loc. iSplit; first done.
      iSplitR; first iApply wp_if_precond_null. iLeft. iSplit; first done.
      iFrame "HR". iExists (Raised e), mid. iFrame "Hw". iSplit; first done.
      iPureIntro. by exists (Raised e), mid.
  Qed.

  Lemma wp_use_result client pop measure dec p iv n (R : iProp Σ) :
    val_to_Z iv ssize_t = Some n ->
    fntbl_entry client (impl_client_list_pop_length measure dec pop) -∗
    measure_on measure -∗ decref_spec runtime owned release dec -∗
    owned_test owned wp_if_precond -∗
    WP call_index pop p iv {{ v, R ∗ object_post runtime owned (first w) v }} -∗
    WP call_index client p iv {{ v, R ∗ measured_post v }}.
  Proof.
    iIntros (Hi) "Hfn Hmeasure Hdec Htest Hpop".
    iApply (wp_use_result_on _ _ _ _ _ _ _ _ Hi
      with "Hfn Hmeasure [Hdec] Htest Hpop"). by iApply release_any.
  Qed.
End UseResult.
