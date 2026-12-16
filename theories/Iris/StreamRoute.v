From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects SourceLine SysObjects SysOutput.
From SnakeEyes.Iris Require Import Contract Bind Effects Indicator LengthConversion Quiet.

(* A failure to find the stream and a failure of its write method both
   lead to the same fallback. In the latter case the stream remains
   rooted throughout fallback, even if the method redirected it. *)
Section Route.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable m : output_model W O E.
  Variable channel : stream.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable retry : O -> effect W unit E.
  Local Notation status := (api_result unit E).
  Local Notation clear := (SysObjects.clear (sys m)).
  Local Notation release := (SysObjects.release (sys m)).

  Variable reset : binding Σ unit unit.
  Variable lookup : binding Σ unit (api_result O E).
  Variable transmit : O -> binding Σ O status.
  Variable recover : binding Σ O status.
  Variable drop : binding Σ O unit.

  Definition file_ref (file : option O) : iProp Σ :=
    match file with Some f => hold f | None => emp%I end.

  Definition lookup_spec :=
    (□ ∀ w, runtime w None -∗ run_effect runtime lookup tt (target m channel) w
      (λ out _, file_ref (Quiet.value out)))%I.
  Definition transmit_spec :=
    (□ ∀ file msg w, hold file -∗ hold msg -∗ runtime w None -∗
      run_effect runtime (transmit file) msg (send m file msg) w
        (λ _ _, hold file ∗ hold msg))%I.
  Definition recover_spec :=
    (□ ∀ msg w, hold msg -∗ runtime w None -∗
      run_effect runtime recover msg (retry msg) w (λ _ _, hold msg))%I.

  Definition try_file file msg :=
    invoke (suppress reset (transmit file)) msg (λ ok,
      match ok with
      | Some _ => finish (Returned tt)
      | None => invoke recover msg finish
      end).

  Definition deliver :=
    dispatch (λ msg, invoke (suppress reset lookup) tt (λ file,
      match file with
      | None => invoke recover msg finish
      | Some f => invoke (try_file f msg) tt (λ out, invoke drop f (λ _, finish out))
      end)).

  Definition route msg file := fallback m file (λ f, send m f msg) (retry msg).

  Lemma with_file file msg w :
    clear_spec runtime clear reset -∗ transmit_spec -∗ recover_spec -∗
    hold file -∗ hold msg -∗ runtime w None -∗
    run_effect runtime (try_file file msg) tt (route msg (Some file)) w
      (λ _ _, hold file ∗ hold msg).
  Proof.
    iIntros "#Hreset #Hsend #Hretry Hfile Hmsg Hw".
    iPoseProof (run_quiet runtime clear reset (transmit file) msg (send m file msg) w
      (λ _, hold file ∗ hold msg)%I with "Hreset (Hsend Hfile Hmsg Hw)") as "H".
    iApply (run_wand with "H"). iIntros ([[]|]) "H".
    - iDestruct "H" as (after Hdone) "[Hrefs Hw]". iExists after.
      iFrame. iPureIntro. by left.
    - iDestruct "H" as (mid Hfail) "[[Hfile Hmsg] Hw]".
      iApply (run_wand with "(Hretry Hmsg Hw)"). iIntros (out) "H".
      iDestruct "H" as (after Hrun) "[Hmsg Hw]". iExists after. iFrame.
      iPureIntro. right. by exists mid.
  Qed.

  Definition spec (entry : binding Σ O status) :=
    (□ ∀ msg w, hold msg -∗ runtime w None -∗
      run_effect runtime entry msg (with_target m channel (route msg)) w
        (λ _ _, hold msg))%I.

  Theorem from_services :
    clear_spec runtime clear reset -∗ lookup_spec -∗ transmit_spec -∗ recover_spec -∗
    drop_value_spec runtime hold release drop -∗ spec deliver.
  Proof.
    iIntros "#Hreset #Hlookup #Hsend #Hretry #Hdrop !>" (msg w) "Hmsg Hw".
    iPoseProof (run_quiet runtime clear reset lookup tt (target m channel) w
      file_ref with "Hreset (Hlookup Hw)") as "H".
    iApply (run_wand with "H"). iIntros ([file|]) "H".
    - iDestruct "H" as (ready Hgot) "[Hfile Hw]".
      iPoseProof (with_file file msg ready with "Hreset Hsend Hretry Hfile Hmsg Hw") as "H".
      iApply (run_wand with "H"). iIntros (out) "H".
      iDestruct "H" as (sent Hsent) "[[Hfile Hmsg] Hw]".
      iApply (run_wand with "(Hdrop Hfile Hw)"). iIntros (_) "H".
      iDestruct "H" as (after Hdrop) "Hw". iExists after. iFrame.
      iPureIntro. exists (Some file), ready. split; first done. by exists sent.
    - iDestruct "H" as (ready Hmiss) "[_ Hw]".
      iApply (run_wand with "(Hretry Hmsg Hw)"). iIntros (out) "H".
      iDestruct "H" as (after Hrun) "[Hmsg Hw]". iExists after. iFrame.
      iPureIntro. by exists None,ready.
  Qed.
End Route.
