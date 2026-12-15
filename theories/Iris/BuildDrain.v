From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects BuildValue BuildDrain.
From SnakeEyes.Iris Require Import Contract Effects Bind Methods BuildJob LengthConversion ReleaseAll.

Record services (Σ : gFunctors) (O E : Type) := Services {
  reserve : binding Σ (nat * E) (option E);
  take_error : binding Σ unit E;
  put_error : binding Σ E unit;
  drop : binding Σ O unit
}.
Arguments Services {Σ O E} _ _ _ _.
Arguments reserve {Σ O E} _.
Arguments take_error {Σ O E} _.
Arguments put_error {Σ O E} _.
Arguments drop {Σ O E} _.

Section Drain.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable m : build_model W O E.
  Variable replace : E -> E -> W -> W -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable raised : E -> iProp Σ.
  Variable svc : services Σ O E.
  Local Notation task := (job Σ W O E).
  Local Notation loans := (λ xs, ([∗ list] x ∈ xs, hold x)%I).

  Definition reserve_spec :=
    (□ ∀ n w e, runtime w (Some e) -∗
      run (reserve svc) (n,e) (λ fault, ∃ after,
        ⌜scratch m n w e fault after⌝ ∗ runtime after (Some (active e fault))))%I.
  Definition take_spec :=
    (□ ∀ w e, runtime w (Some e) -∗ run (take_error svc) tt
      (λ saved, ⌜saved = e⌝ ∗ raised saved ∗ runtime w None))%I.
  Definition put_spec :=
    (□ ∀ saved w previous, raised saved -∗ runtime w previous -∗
      run (put_error svc) saved (λ _, ∃ after,
        ⌜restore replace saved previous w after⌝ ∗ runtime after (Some saved)))%I.
  Definition drop_spec :=
    (□ ∀ x w err, hold x -∗ runtime w err -∗
      run (drop svc) x (λ _, ∃ after, ⌜release m x err w after⌝ ∗ runtime after err))%I.
  Definition spec := (reserve_spec ∗ take_spec ∗ put_spec ∗ drop_spec)%I.

  Definition release_all (held : list O) : program Σ unit :=
    invoke (drain_binding (drop svc)) held finish.

  (* Executable control flow depends only on the child programs. *)
  Local Notation step := (program Σ (api_result O E)).

  Fixpoint walk_ops (jobs : list step) (keep : bool) (held : list O) : program Σ unit :=
    match jobs with
    | [] => release_all held
    | j :: more =>
        invoke (take_error svc) tt (λ saved,
          invoke j tt (λ out,
            invoke (put_error svc) saved (λ _,
              match out with
              | Raised _ => walk_ops more keep held
              | Returned x =>
                  if keep then walk_ops more true (x :: held)
                  else invoke (drop svc) x (λ _, walk_ops more false held)
              end)))
    end.

  Definition discard_ops (jobs : list step) (e : E) : program Σ E :=
    invoke (reserve svc) (length jobs,e) (λ fault,
      invoke (walk_ops jobs (buffered fault) []) tt (λ _, finish (active e fault))).

  Definition walk_code (jobs : list task) := walk_ops (code <$> jobs).
  Definition discard_code (jobs : list task) := discard_ops (code <$> jobs).

  Lemma release_many held err w :
    drop_spec -∗ loans held -∗ runtime w err -∗
    run (release_all held) tt (λ _, ∃ after,
      ⌜OnError.release_all (release m) held err w after⌝ ∗ runtime after err).
  Proof.
    iIntros "#H Hp Hw".
    iApply (run_release_all runtime hold (release m) (drop svc) held err w with "[] Hp Hw").
    iIntros "!>" (x saved world) "Hx Hworld". by iApply ("H" with "Hx Hworld").
  Qed.

  Lemma release_roots held saved w :
    drop_spec -∗ loans held -∗ runtime w (Some saved) -∗
    run (release_all held) tt (λ _, ∃ after,
      ⌜dispose m held saved w after⌝ ∗ runtime after (Some saved)).
  Proof. exact (release_many held (Some saved) w). Qed.

  Lemma run_walk jobs keep held w saved :
    spec -∗ prepared runtime hold jobs -∗ loans held -∗ runtime w (Some saved) -∗
    run (walk_code jobs keep held) tt (λ _, ∃ after,
      ⌜walk m replace (action <$> jobs) keep saved held w after⌝ ∗
      returned jobs ∗ runtime after (Some saved)).
  Proof.
    iIntros "(_ & #Htake & #Hput & #Hdrop)".
    iInduction jobs as [|j more] "IH" forall (keep held w); iIntros "Hjobs Hheld Hw".
    - iPoseProof (release_roots held saved w with "Hdrop Hheld Hw") as "Hall".
      iApply (run_wand with "Hall").
      iIntros (_) "H". iDestruct "H" as (after Hd) "Hw".
      iExists after. iFrame. by rewrite /returned /=.
    - iDestruct "Hjobs" as "[Hjob Hmore]".
      iApply (run_wand with "(Htake Hw)"). iIntros (e) "(-> & He & Hw)".
      iApply (run_wand with "(Hjob Hw)"). iIntros (out) "H".
      iDestruct "H" as (mid Hjob) "[[Hback Hx] Hw]".
      iApply (run_wand with "(Hput He Hw)"). iIntros (_) "H".
      iDestruct "H" as (ready Hput) "Hw". destruct out as [x|err].
      + destruct keep.
        * iPoseProof ("IH" $! true (x :: held) ready with "Hmore [Hx Hheld] Hw") as "Hwalk".
          { by iFrame. }
          iApply (run_wand with "Hwalk").
          iIntros (_) "H". iDestruct "H" as (after Hrun) "[Hrest Hw]".
          iExists after. iFrame. iPureIntro. by exists (Returned x),mid,ready.
        * iApply (run_wand with "(Hdrop Hx Hw)"). iIntros (_) "H".
          iDestruct "H" as (next Hdrop) "Hw".
          iPoseProof ("IH" $! false held next with "Hmore Hheld Hw") as "Hwalk".
          iApply (run_wand with "Hwalk").
          iIntros (_) "H". iDestruct "H" as (after Hrun) "[Hrest Hw]".
          iExists after. iFrame. iPureIntro. exists (Returned x),mid,ready.
          split; first done. split; first done. by exists next.
      + iPoseProof ("IH" $! keep held ready with "Hmore Hheld Hw") as "Hwalk".
        iApply (run_wand with "Hwalk").
        iIntros (_) "H". iDestruct "H" as (after Hrun) "[Hrest Hw]".
        iExists after. iFrame. iPureIntro. by exists (Raised err),mid,ready.
  Qed.

  Theorem run_discard jobs original w :
    spec -∗ prepared runtime hold jobs -∗ runtime w (Some original) -∗
    run (discard_code jobs original) tt (λ e, ∃ after,
      ⌜discard m replace (action <$> jobs) original w e after⌝ ∗
      returned jobs ∗ runtime after (Some e)).
  Proof.
    iIntros "#Hsvc Hjobs Hw". iPoseProof (bi.sep_elim_l with "Hsvc") as "#Hreserve".
    rewrite /discard_code /discard_ops length_fmap.
    iApply (run_wand with "(Hreserve Hw)"). iIntros (fault) "H".
    iDestruct "H" as (start Hs) "Hw".
    iPoseProof (run_walk jobs (buffered fault) [] start _ with "Hsvc Hjobs [] Hw") as "Hrun"; first done.
    iApply (run_wand with "Hrun").
    iIntros (_) "H". iDestruct "H" as (after Hwalk) "[Hback Hw]".
    iExists after. iFrame. iPureIntro. exists fault,start. by rewrite length_fmap.
  Qed.
End Drain.
