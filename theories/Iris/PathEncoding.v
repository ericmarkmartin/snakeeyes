From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text PathConversion PathDispatch PathEncoding.
From SnakeEyes.Iris Require Import Contract Effects Methods Argument Loan RootedOperation
  Consumption LengthConversion Publication Realization RealizeEffects StorageRead
  EffectConsequence PathDispatch.

Section Conversion.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable m : path_model W O E.
  Variable kind : path_kind.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable s : path_services Σ O E.
  Local Notation result := (api_result O E).
  Local Notation refs := (success_refs hold).
  Variable codec : binding Σ (O * text) result.

  Definition codec_spec : iProp Σ :=
    (□ ∀ x source data w, ⌜source <> kind ∧ view m w x = Some (source,data)⌝ -∗
      hold x -∗ runtime w None -∗ run_effect runtime codec (x,data)
        (transcode m kind x data) w (λ out _, hold x ∗ refs out))%I.

  Definition read_path := storage_read runtime (view m).
  Definition inspect_entry := check_entry runtime s (zero_free m) (EmbeddedNUL kind).
  Definition transcode_entry data := reindex_binding codec (λ x, (x,data)).
  Definition exchange_entry data :=
    chain_binding (cleanup_binding (transcode_entry data) (drop s)) inspect_entry.

  Definition finish : binding Σ O result.
  Proof.
    refine {| run := λ path Φ, run read_path path (λ r,
      run (if same_kind r.1 kind then inspect_entry else exchange_entry r.2) path Φ) |}.
    iIntros (path Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros (r) "H". by iApply (run_wand with "H Hk").
  Defined.
  Definition convert_entry := chain_binding (resolve_entry m runtime s) finish.

  Lemma inspect_ok : services m runtime hold s -∗
    consuming runtime hold hold (inspect_output m kind) inspect_entry.
  Proof. iIntros "#(_ & _ & _ & Hdrop & Hfail)". by iApply (check_ok with "Hfail Hdrop"). Qed.

  (* The input stays rooted through transcoding. The result stays rooted
     through release of the input and goes on to the zero check. *)
  Lemma run_exchange path source data w :
    source <> kind -> view m w path = Some (source,data) ->
    services m runtime hold s -∗ codec_spec -∗ hold path -∗ runtime w None -∗
    run_effect runtime (exchange_entry data) path (exchange m kind path data) w
      (λ out _, refs out).
  Proof.
    iIntros (Hdifferent Hv) "#Hs #Hcodec Hpath Hw".
    iPoseProof (inspect_ok with "Hs") as "#Hinspect".
    iDestruct "Hs" as "#(_ & _ & _ & Hdrop & _)".
    iApply (run_chain runtime _ inspect_entry path
      (cleanup (release m) path (transcode m kind path data))
      (inspect_output m kind) w (λ out _, refs out)%I _ with "[Hpath Hw]").
    - iApply (run_cleanup runtime (transcode_entry data) (drop s) path
        (transcode m kind path data) (release m) w
        (λ out _, hold path ∗ refs out)%I _ with "[Hpath Hw]").
      + by iApply ("Hcodec" $! path source data w with "[] Hpath Hw").
      + iIntros (out mid _) "[Hpath Hout] Hw".
        iApply (run_wand with "(Hdrop Hpath Hw)"). iIntros (_) "H".
        iDestruct "H" as (after Hdrop) "Hw". iExists after. by iFrame.
    - by iIntros.
    - iIntros (output mid _) "Hout Hw". by iApply ("Hinspect" with "Hout Hw").
  Qed.

  Lemma run_finish path source data w :
    valid_transcode m kind -> view m w path = Some (source,data) ->
    services m runtime hold s -∗ codec_spec -∗ hold path -∗ runtime w None -∗
    run_effect runtime finish path (make_path m kind path) w (λ out _, refs out).
  Proof.
    iIntros (Hvalid Hv) "#Hs #Hcodec Hpath Hw".
    iApply (run_storage_read runtime (view m) w None path _ _ Hv with "Hw"). iIntros "Hw".
    iApply (run_effect_weaken runtime _ path
      (λ w, if same_kind source kind then inspect_output m kind path w
            else exchange m kind path data w) (make_path m kind path) w _).
    - intros out after. by apply (choose_path m kind path source data w _ _ Hvalid Hv).
    - cbn [fst snd]. destruct (same_kind source kind) eqn:Hkind.
      + by iApply (inspect_ok with "Hs Hpath Hw").
      + have Hne : source <> kind by intros ->; destruct kind.
        iApply (run_exchange path source data w Hne Hv with "Hs Hcodec Hpath Hw").
  Qed.

  Theorem implement_convert :
    valid_transcode m kind -> services m runtime hold s -∗ codec_spec -∗
    rooted_operation runtime hold (convert m kind) convert_entry.
  Proof.
    iIntros (Hvalid) "#Hs #Hcodec". iIntros "!>" (x w) "Hx Hw".
    iPoseProof (implement_resolve with "Hs") as "#Hresolve".
    iApply (run_chain runtime (resolve_entry m runtime s) finish x
      (resolve m x) (make_path m kind) w _ _ with "(Hresolve Hx Hw)").
    - by iIntros (e mid _) "[$ _]".
    - iIntros (path mid Hdone) "[Hx Hpath] Hw".
      destruct (resolved m _ _ _ _ Hdone) as (source & data & Hv).
      iPoseProof (run_finish path source data mid Hvalid Hv with "Hs Hcodec Hpath Hw") as "H".
      by iApply (run_effect_frame with "Hx H").
  Qed.

  Theorem realize_convert :
    available s -> realizable codec -> realizable convert_entry.
  Proof.
    intros Hav Hcodec. apply realize_chain; first by apply realize_resolve.
    destruct Hav as (_ & _ & _ & Hdrop & Hcomplain).
    have Hi : realizable inspect_entry by apply realize_check.
    have Hex data : realizable (exchange_entry data).
    { apply realize_chain; last done. apply realize_cleanup; last done.
      by apply realize_reindex. }
    iIntros (x Φ) "H". iMod (realize_storage_read runtime (view m) x _ with "H")
      as ([source data]) "H". simpl. destruct (same_kind source kind).
    - by iApply Hi.
    - by iApply Hex.
  Qed.
End Conversion.
