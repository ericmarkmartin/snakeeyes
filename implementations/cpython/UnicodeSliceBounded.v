From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CPython Require Import GCHeader GCTrackFrame NoMemoryGuard ReserveState
  UnicodeUnit UnicodeClass UnicodeJoinSource UnicodeSliceRanges UnicodeASCIIReserve
  UnicodeUnitReserve UnicodeSliceGuard UnicodeSliceAligned UnicodeUnitBindings UnicodeSliceUnits.

Local Open Scope Z_scope.

Section Coverage.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : text_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable oom : oom_env.
  Variable gc : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.

  (* A single allocation bound covers every substring of a Latin-1
     row. This profile leaves no scanner call for the client to prove. *)
  Definition us_covered p x s :=
    match class_width (ui_class x) with
    | ByteWidth => loc_in_bounds (ui_payload p x) (length s + us_padding (ui_payload p x) s)
    | _ => True%I
    end.

  Lemma us_covered_exact p x s :
    ((ui_payload p x).2 + Z.of_nat (length s) + 1) mod 8 = 0 ->
    loc_in_bounds (ui_payload p x) (length s + 1) -∗ us_covered p x s.
  Proof.
    intros Hlimit. rewrite /us_covered (us_terminator _ _ Hlimit).
    iIntros "Hb". by destruct (class_width (ui_class x)).
  Qed.

  Definition us_funded new rt inner p input s (_ _ : Z) (_ : W) :=
    if class_ascii (ui_class input)
    then uka_loans model inner owned token oom gc d t interp cls mt new rt
    else (uu_loans token model inner owned oom gc d t interp cls mt new rt ∗
      us_covered p input s)%I.

  Lemma us_funded_rows e u b links new rt :
    us_calls e u b links new rt -∗
    ul_ranges_by model runtime receiver e links (us_funded new rt) -∗
    ul_ranges_by model runtime receiver e links (us_supply model owned token oom gc d t interp cls mt b new rt).
  Proof.
    iIntros "(_ & _ & _ & #Hscan & _) #Hrows !>" (p x s i j w Hview) "Hp Hw".
    iDestruct ("Hrows" $! p x s i j w with "[] Hp Hw") as (input inner Hshape)
      "(Hentries & Hsrc & Hw & Hclose & Hsupply)"; first done.
    iExists input, inner. iFrame. iSplit; first done.
    iIntros (Hsel). iSpecialize ("Hsupply" with "[]"); first done.
    rewrite /us_supply /us_funded. destruct (class_ascii (ui_class input)); first done.
    iDestruct "Hsupply" as "[$ Hbound]".
    destruct (class_width (ui_class input)) eqn:Hwidth.
    - iPoseProof ("Hscan" $! ByteWidth) as "#Hfn".
      iApply (us_guard_aligned _ _ _ _ _ _ Hwidth (proj1 Hsel) with "Hfn").
      by iEval (rewrite /us_covered Hwidth) in "Hbound".
    - by rewrite /us_guard Hwidth.
    - by rewrite /us_guard Hwidth.
  Qed.
End Coverage.
