From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CPython Require Import GCHeader GCTrackFrame NoMemoryGuard ReserveState
  InitReserve CharWrite UnicodeClass UnicodeNewFrame UnicodeNewStorage UnicodeJoinSource UnicodeJoinText
  UnicodeSliceFrame UnicodeSliceSpan UnicodeSliceSource UnicodeSliceLoan UnicodeSliceRanges
  UnicodeKindDispatch UnicodeSliceBuilders UnicodeASCIIReserve UnicodeUnitReserve UnicodeUnitChecks
  UnicodeSliceGuard UnicodeUnitBindings.

Section Rows.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : text_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable oom : oom_env.
  Variable gc : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.

  (* Only Latin-1 inputs can need more than the enclosing string's
     byte extent to justify a comparison pointer in the scanner.
     Neither the ASCII fast path nor a wide scanner needs that loan. *)
  Definition us_supply b new rt inner p input s i j (_ : W) :=
    if class_ascii (ui_class input)
    then uka_loans model inner owned token oom gc d t interp cls mt new rt
    else (uu_loans token model inner owned oom gc d t interp cls mt new rt ∗
      us_guard (us_scan b (class_width (ui_class input))) p input s i j)%I.

  Theorem us_unit_rows e u b links new h N rt tbl :
    runtime_global h = reserve_runtime d ->
    us_calls e u b links new rt -∗
    new_services token new h (ch_new (us_character b)) N rt tbl -∗
    recovery_entries oom gc d (nu_nomemory new) -∗
    ul_ranges_by model runtime receiver e links (us_supply b new rt) -∗
    ul_ranges model runtime receiver owned e links.
  Proof.
    iIntros (Hrt) "#Hcalls #Hsvc #Hrecover Hrows".
    iApply (ul_ranges_from with "[] Hrows").
    iIntros "!>" (inner p input s i j w (Htext & Hsize & Ha) (Hi & Hj & Hpart)) "#Hb Hsupply".
    iEval (rewrite /us_supply) in "Hsupply".
    have [_ [Hfit _]] := Htext. destruct (class_ascii (ui_class input)) eqn:Hascii.
    - have Hclass : ui_class input = CompactASCII by destruct (ui_class input).
      iPoseProof (us_ascii_entries _ _ _ _ _ _ _ _ _ _ with "Hcalls Hsvc") as "#Hcode".
      iPoseProof (wp_ascii_reserved_builder model inner owned token oom gc d t interp cls mt
        e (us_ascii b) links new h N rt tbl Hrt with "Hcode Hsvc Hrecover Hsupply") as "#Hbuild".
      iEval (rewrite -Hclass) in "Hbuild".
      iIntros "Hspan Hw". iApply ("Hbuild" with "[] [] [] Hspan Hw").
      + by iPureIntro; apply ul_fits.
      + by iPureIntro; apply ul_sized_span.
      + by iPureIntro; apply ul_aligned_start.
    - iDestruct "Hsupply" as "[Hloans Hguard]".
      iPoseProof "Hcalls" as "(#Hkind & _ & _ & #Hscan & _ & _ & _ & _ & _ & #Hwrite)".
      iPoseProof (us_checks_source _ p input s i j Htext Hi with "Hscan Hb Hguard") as "Hchecks".
      iPoseProof ("Hwrite" $! CompactLatin) as "[_ #Hdata]".
      iPoseProof (uu_reserved token model inner owned oom gc d t interp cls mt
        (us_units b new (class_width (ui_class input))) (us_character b) links new h N rt tbl Hrt
        with "Hsvc Hsvc Hrecover Hdata Hloans") as "Hservices".
      iPoseProof (us_unit_entries _ _ _ _ _ _ (ui_class input) with "Hcalls") as "#Hcode".
      rewrite /ul_handler /ul_consume Hascii. iIntros "Hspan Hw" (kv nv Hk Hn).
      iApply (wp_PyUnicode_FromKindAndData _ _ _ _ _ _ _ _ Hk Hn with "Hkind").
      iApply uk_route_units.
      by iApply (wp_uu_checked_input _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (ul_fits _ _ _ _ Hfit) (ul_aligned_start _ _ _ Ha)
        with "Hcode Hservices Hchecks Hspan Hw").
  Qed.
End Rows.
