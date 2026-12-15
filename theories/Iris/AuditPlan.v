From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text BuildPlan Audit AuditPlan.
From SnakeEyes.Iris Require Import Contract Effects Bind Methods BuildJob BuildCall AuditPhase.

(* The contract distinguishes reading the format and arguments from
   running the converters. Both happen after the audit check. Only the
   latter consumes the linear resources for a nonempty argument plan. *)
Section Call.
  Context {Σ : gFunctors} {W O C E A S F B : Type}.
  Variable m : audit_model W O C E.
  Variable pack : list O -> effect W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable bytes : S -> text -> iProp Σ.
  Variable format : F -> plan A -> iProp Σ.
  Variable source : B -> plan A -> iProp Σ.
  Variable before after : plan A -> iProp Σ.
  Variable build : plan A -> effect W O E.
  Local Notation status := (api_result unit E).
  Local Notation result := (api_result O E).
  Local Notation arg := (S * F * B)%type.
  Local Notation operation event p := (AuditPlan.run m pack event (nonempty p) (build p)).
  Local Notation active p := (AuditPlan.prepare m pack (nonempty p) (build p)).

  Definition back p w := conditional (before p) (after p) (used m (nonempty p) w).

  Definition spec (entry : binding Σ arg status) :=
    (□ ∀ s f b event p saved w, bytes s event -∗ format f p -∗ source b p -∗
      before p -∗ runtime w saved -∗ run entry (s,f,b) (λ out, ∃ final,
        ⌜operation event p saved w out final⌝ ∗ bytes s event ∗ format f p ∗
        source b p ∗ back p w ∗ runtime final (indicator saved out)))%I.

  Lemma disabled entry s f b event p saved w :
    enabled m w = false ->
    spec entry -∗ bytes s event -∗ format f p -∗ source b p -∗ before p -∗ runtime w saved -∗
    run entry (s,f,b) (λ out, ⌜out = Returned tt⌝ ∗ bytes s event ∗ format f p ∗
      source b p ∗ before p ∗ runtime w saved).
  Proof.
    iIntros (Hoff) "#Hapi Hs Hf Hb Hin Hw".
    iApply (run_wand with "(Hapi Hs Hf Hb Hin Hw)"). iIntros (out) "H".
    iDestruct "H" as (final Hrun) "(Hs & Hf & Hb & Hback & Hw)".
    apply (skipped _ _ _ _ _ _ _ _ _ Hoff) in Hrun as [-> ->].
    iEval (rewrite /back /used Hoff) in "Hback". by iFrame.
  Qed.

  Lemma converter_failure entry s f b event p saved w :
    enabled m w = true -> nonempty p = true ->
    (∀ x mid, ¬ build p w (Returned x) mid) ->
    spec entry -∗ bytes s event -∗ format f p -∗ source b p -∗ before p -∗ runtime w saved -∗
    run entry (s,f,b) (λ out, ∃ e mid final,
      ⌜out = Raised e ∧ build p w (Raised e) mid ∧
        match saved with None => final = mid | Some old => release_saved m old e mid final end⌝ ∗
      bytes s event ∗ format f p ∗ source b p ∗ after p ∗ runtime final (Some e)).
  Proof.
    iIntros (Hon Hne Hfail) "#Hapi Hs Hf Hb Hin Hw".
    iApply (run_wand with "(Hapi Hs Hf Hb Hin Hw)"). iIntros (out) "H".
    iDestruct "H" as (final Hrun) "(Hs & Hf & Hb & Hback & Hw)".
    rewrite Hne in Hrun.
    apply (refused _ _ _ _ _ _ _ _ Hon Hfail) in Hrun as (e & mid & Hbuild & -> & Hdone).
    iEval (rewrite /back /used Hon Hne) in "Hback".
    iExists e,mid,final. by iFrame.
  Qed.

  Context {D V : Type}.
  Variable hold : O -> iProp Σ.
  Variable project : plan A -> D.
  Variable read : binding Σ (F * B) D.
  Variable make : D -> program Σ result.
  Variable saved_ref : option E -> V -> iProp Σ.
  Variable displace : option E -> E -> W -> W -> Prop.
  Variable check : program Σ (option bool).
  Variable take : program Σ V.
  Variable restore discard : binding Σ V unit.
  Variable send : S -> bool -> binding Σ O status.
  Variable drop : binding Σ O unit.

  Definition make_spec :=
    (□ ∀ p, before p -∗ ready runtime hold (Job (active p) (make (project p))
      (conditional (before p) (after p) (nonempty p))))%I.

  Definition lazy_job f b p :=
    Job (active p) (invoke read (f,b) make)
      (format f p ∗ source b p ∗ conditional (before p) (after p) (nonempty p))%I.

  Lemma lazy_ready f b p :
    read_spec format source project read -∗ make_spec -∗
    format f p ∗ source b p ∗ before p -∗ ready runtime hold (lazy_job f b p).
  Proof.
    iIntros "#Hread #Hmake (Hf & Hb & Hin)" (w) "Hw".
    iApply (run_wand with "(Hread Hf Hb)"). iIntros (d) "(-> & Hf & Hb)".
    iApply (run_wand with "(Hmake Hin Hw)"). iIntros (out) "H".
    iDestruct "H" as (final Hrun) "[[Hback Hout] Hw]". iExists final. by iFrame.
  Qed.

  Definition implement : binding Σ arg status :=
    dispatch (λ a, dispatch_event check take restore discard (send a.1.1) drop
      (invoke read (a.1.2,a.2) make)).

  Theorem link :
    (□ ∀ s event, AuditPhase.spec m runtime hold saved_ref displace check take restore
      discard (send s) drop event (bytes s event)) -∗
    read_spec format source project read -∗ make_spec -∗ spec implement.
  Proof.
    iIntros "#Hphase #Hread #Hmake !>" (s f b event p saved w) "Hs Hf Hb Hin Hw".
    iPoseProof (execute m runtime hold saved_ref displace check take restore discard (send s)
      drop event (bytes s event) (lazy_job f b p) (format f p ∗ source b p ∗ before p)%I saved w
      with "Hphase [] [$Hf $Hb $Hin] Hs Hw") as "H".
    { by iApply (lazy_ready with "Hread Hmake"). }
    iApply (run_wand with "H"). iIntros (out) "H".
    iDestruct "H" as (final Hrun) "(Hs & Hr & Hw)". iExists final.
    iFrame "Hs Hw". iSplit; first done.
    rewrite /back /used. by destruct (enabled m w).
  Qed.
End Call.
