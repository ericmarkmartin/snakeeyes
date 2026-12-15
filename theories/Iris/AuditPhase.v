From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Exception Text Audit.
From SnakeEyes.Iris Require Import Contract Effects Bind Methods LengthConversion Reference BuildJob.

(* Test whether there is work before taking the old exception or
   spending any converter inputs. The tracing flag is captured here,
   before a converter can change the world. *)
Section Phase.
  Context {Σ : gFunctors} {W O C E V : Type}.
  Variable m : audit_model W O C E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable saved_ref : option E -> V -> iProp Σ.
  Variable displace : option E -> E -> W -> W -> Prop.
  Local Notation status := (api_result unit E).
  Local Notation args := (api_result O E).
  Variable check : program Σ (option bool).
  Variable take : program Σ V.
  Variable restore discard : binding Σ V unit.
  Variable send : bool -> binding Σ O status.
  Variable drop : binding Σ O unit.
  Variable event : text.
  Variable name : iProp Σ.

  Definition check_spec :=
    (□ ∀ w err, runtime w err -∗ run check tt (λ choice,
      ⌜choice = if enabled m w then Some (tracing_enabled m w) else None⌝ ∗ runtime w err))%I.
  Definition discard_spec :=
    (□ ∀ w saved v e, saved_ref saved v -∗ runtime w (Some e) -∗
      run discard v (λ _, ∃ final,
        ⌜match saved with Some old => release_saved m old e w final | None => final = w end⌝ ∗
        runtime final (Some e)))%I.
  Definition send_spec :=
    (□ ∀ tracing x w, name -∗ hold x -∗ runtime w None -∗
      run_effect runtime (send tracing) x (notify m tracing event x) w
        (λ _ _, name ∗ hold x))%I.

  Definition spec :=
    (check_spec ∗ take_spec runtime saved_ref take ∗
     replace_spec runtime saved_ref displace restore ∗ discard_spec ∗ send_spec ∗
     drop_value_spec runtime hold (release m) drop)%I.

  Definition notify_with tracing (prepare : program Σ args) :=
    chain_binding prepare (cleanup_binding (send tracing) drop).

  Lemma notify_ready tracing j w :
    send_spec -∗ drop_value_spec runtime hold (release m) drop -∗
    ready runtime hold j -∗ name -∗ runtime w None -∗
    run_effect runtime (notify_with tracing (code j)) tt
      (chain (action j) (λ x, cleanup (release m) x (notify m tracing event x))) w
      (λ _ _, name ∗ returns j).
  Proof.
    iIntros "#Hsend #Hdrop Hprepare Hname Hw".
    iPoseProof (run_effect_frame with "Hname (Hprepare Hw)") as "H".
    iApply (run_chain with "H").
    - by iIntros (e after _) "[$ [$ _]]".
    - iIntros (x mid _) "(Hname & Hback & Hx) Hw".
      iApply (run_cleanup with "(Hsend Hname Hx Hw)").
      iIntros (out done _) "[Hname Hx] Hw". iApply (run_wand with "(Hdrop Hx Hw)").
      iIntros (_) "H". iDestruct "H" as (after Hr) "Hw". iExists after. by iFrame.
  Qed.

  Definition exit (out : status) :=
    match out with Returned _ => restore | Raised _ => discard end.
  Definition active (tracing : bool) (prepare : program Σ args) :=
    invoke take tt (λ old, invoke (notify_with tracing prepare) tt (λ out,
      invoke (exit out) old (λ _, finish out))).
  Definition dispatch_event (prepare : program Σ args) :=
    invoke check tt (λ choice,
      match choice with
      | None => finish (Returned tt)
      | Some tracing => active tracing prepare
      end).

  Theorem execute j (before : iProp Σ) saved w :
    spec -∗ (before -∗ ready runtime hold j) -∗ before -∗ name -∗ runtime w saved -∗
    run (dispatch_event (code j)) tt (λ out, ∃ final,
      ⌜audit m event (action j) saved w out final⌝ ∗
      name ∗ (if enabled m w then returns j else before) ∗ runtime final (indicator saved out)).
  Proof.
    iIntros "(#Hcheck & #Htake & #Hrestore & #Hdiscard & #Hsend & #Hdrop) Hjob Hb Hname Hw".
    iApply (run_wand with "(Hcheck Hw)"). iIntros (choice) "[-> Hw]".
    destruct (enabled m w) eqn:Hon; last first.
    { iExists w. iSplit; first by iPureIntro; rewrite /audit Hon. by iFrame. }
    iApply (run_wand with "(Htake Hw)"). iIntros (old) "[Hold Hw]".
    iPoseProof (notify_ready (tracing_enabled m w) j w with "Hsend Hdrop (Hjob Hb) Hname Hw") as "H".
    iApply (run_wand with "H"). iIntros (out) "H".
    iDestruct "H" as (mid Hrun) "[[Hname Hback] Hw]". destruct out as [[]|e].
    - iApply (run_wand with "(Hrestore Hold Hw)"). iIntros (_) "H".
      iDestruct "H" as (final ->) "Hw". iExists mid. iFrame.
      iPureIntro. rewrite /audit Hon. by exists mid.
    - iApply (run_wand with "(Hdiscard Hold Hw)"). iIntros (_) "H".
      iDestruct "H" as (final Hrelease) "Hw". iExists final. iFrame.
      iPureIntro. rewrite /audit Hon. exists mid. by destruct saved.
  Qed.
End Phase.
