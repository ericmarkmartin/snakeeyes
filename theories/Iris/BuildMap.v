From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects BuildValue BuildDrain BuildMap.
From SnakeEyes.Iris Require Import Contract Effects Bind Methods BuildJob BuildDrain.

Record dict_entries (Σ : gFunctors) (O E : Type) := DictEntries {
  new : program Σ (api_result O E);
  set : binding Σ (O * O * O) (api_result unit E);
  report : program Σ E
}.
Arguments DictEntries {Σ O E} _ _ _.
Arguments new {Σ O E} _.
Arguments set {Σ O E} _.
Arguments report {Σ O E} _.

Section Dictionary.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable m : build_model W O E.
  Variable replace : E -> E -> W -> W -> Prop.
  Variable ops : mapping W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable raised : E -> iProp Σ.
  Variable svc : services Σ O E.
  Variable impl : dict_entries Σ O E.
  Local Notation task := (job Σ W O E).
  Local Notation drain := (BuildDrain.spec m replace runtime hold raised svc).
  Local Notation result := (api_result O E).
  Local Notation loans xs := ([∗ list] x ∈ xs, hold x)%I.

  Definition new_spec :=
    (□ ∀ w, runtime w None -∗ run_effect runtime (new impl) tt (fresh ops) w
      (λ out _, success_refs hold out))%I.
  Definition set_spec :=
    (□ ∀ d k v w, hold d -∗ hold k -∗ hold v -∗ runtime w None -∗
      run_effect runtime (set impl) (d,k,v) (assign ops d k v) w
        (λ _ _, hold d ∗ hold k ∗ hold v))%I.
  Definition report_spec :=
    (□ ∀ w, runtime w None -∗ run (report impl) tt
      (λ e, ∃ after, ⌜malformed ops w e after⌝ ∗ runtime after (Some e)))%I.
  Definition spec := (new_spec ∗ set_spec ∗ report_spec)%I.

  Local Notation step := (program Σ result).

  Definition fail_ops (more : list step) live err : program Σ result :=
    invoke (discard_ops svc more err) tt (λ e,
      invoke (release_all svc live) tt (λ _, finish (Raised e))).

  Definition insert_ops d k v (more : list step) (next : program Σ result) :=
    invoke (set impl) (d,k,v) (λ status,
      match status with
      | Raised e => fail_ops more [k;v;d] e
      | Returned _ => invoke (drop svc) k (λ _, invoke (drop svc) v (λ _,next))
      end).

  Fixpoint entries_ops (ps : list (step * step)) (d : O) : program Σ result :=
    match ps with
    | [] => finish (Returned d)
    | (key,value) :: more => invoke key tt (λ got,
        match got with
        | Raised e => fail_ops (value :: units more) [d] e
        | Returned k => invoke value tt (λ item,
            match item with
            | Raised e => fail_ops (units more) [k;d] e
            | Returned v => insert_ops d k v (units more) (entries_ops more d)
            end)
        end)
    end.

  Definition dict_ops (jobs : list step) : program Σ result :=
    match pairs jobs with
    | None => invoke (report impl) tt (λ e, fail_ops jobs [] e)
    | Some ps => invoke (new impl) tt (λ initial,
        match initial with
        | Raised e => fail_ops jobs [] e
        | Returned d => entries_ops ps d
        end)
    end.

  Definition fail_code (more : list task) := fail_ops (code <$> more).
  Definition insert_code d k v (more : list task) := insert_ops d k v (code <$> more).
  Definition entries_code (ps : list (task * task)) := entries_ops (both code <$> ps).
  Definition dict_code (jobs : list task) := dict_ops (code <$> jobs).

  Definition grouped (jobs : list task) :=
    Job (dictionary m replace ops (action <$> jobs)) (dict_code jobs) (returned jobs).

  Lemma run_fail more live err w :
    drain -∗ prepared runtime hold more -∗ loans live -∗ runtime w (Some err) -∗
    run_effect runtime (fail_code more live err) tt (failure m replace (action <$> more) live err)
      w (λ out _, returned more ∗ success_refs hold out).
  Proof.
    iIntros "#Hsvc Hmore Hlive Hw".
    iPoseProof (run_discard m replace runtime hold raised svc more err w
      with "Hsvc Hmore Hw") as "H".
    iDestruct "Hsvc" as "(_ & _ & _ & #Hdrop)".
    iApply (run_wand with "H"). iIntros (e) "H".
    iDestruct "H" as (cleaned Hd) "[Hback Hw]".
    iPoseProof (release_roots m runtime hold svc live e cleaned with "Hdrop Hlive Hw") as "H".
    iApply (run_wand with "H"). iIntros (_) "H".
    iDestruct "H" as (after Hrelease) "Hw". iExists after. iSplit.
    - iPureIntro. by exists e,cleaned.
    - by iFrame.
  Qed.

  Lemma run_insert d k v more next body w :
    drain -∗ set_spec -∗
    (∀ start, prepared runtime hold more -∗ hold d -∗ runtime start None -∗
       run_effect runtime next tt body start (λ out _, returned more ∗ success_refs hold out)) -∗
    prepared runtime hold more -∗ hold d -∗ hold k -∗ hold v -∗ runtime w None -∗
    run_effect runtime (insert_code d k v more next) tt
      (insert m replace ops d k v (action <$> more) body) w
      (λ out _, returned more ∗ success_refs hold out).
  Proof.
    iIntros "#Hsvc #Hset Hnext Hmore Hd Hk Hv Hw".
    iApply (run_wand with "(Hset Hd Hk Hv Hw)"). iIntros (status) "H".
    iDestruct "H" as (mid Hi) "[(Hd & Hk & Hv) Hw]".
    destruct status as [[]|err].
    - iDestruct "Hsvc" as "(_ & _ & _ & #Hdrop)".
      iApply (run_wand with "(Hdrop Hk Hw)"). iIntros (_) "H".
      iDestruct "H" as (one Hk) "Hw".
      iApply (run_wand with "(Hdrop Hv Hw)"). iIntros (_) "H".
      iDestruct "H" as (two Hv) "Hw".
      iApply (run_wand with "(Hnext Hmore Hd Hw)"). iIntros (out) "H".
      iDestruct "H" as (after Hnext) "H". iExists after. iFrame.
      iPureIntro. exists (Returned tt),mid. split; first done. by exists one,two.
    - iPoseProof (run_fail more [k;v;d] err mid with "Hsvc Hmore [Hk Hv Hd] Hw")
        as "H"; first by iFrame.
      iApply (run_wand with "H"). iIntros (out) "H".
      iDestruct "H" as (after Hfail) "H". iExists after. iFrame.
      iPureIntro. by exists (Raised err),mid.
  Qed.

  Lemma run_entries ps d w :
    drain -∗ set_spec -∗ prepared runtime hold (units ps) -∗ hold d -∗ runtime w None -∗
    run_effect runtime (entries_code ps d) tt (entries m replace ops (both action <$> ps) d) w
      (λ out _, returned (units ps) ∗ success_refs hold out).
  Proof.
    iIntros "#Hsvc #Hset".
    iInduction ps as [|[key value] more] "IH" forall (w); iIntros "Hjobs Hd Hw".
    - iExists w. iSplit; first done. by rewrite /returned /=; iFrame.
    - rewrite /run_effect /entries_code /= units_map.
      iDestruct "Hjobs" as "[Hkey Hjobs]".
      iApply (run_wand with "(Hkey Hw)"). iIntros (got) "H".
      iDestruct "H" as (mid Hkey) "[[Hkey Hk] Hw]". destruct got as [k|err].
      + iDestruct "Hjobs" as "[Hvalue Hmore]".
        iApply (run_wand with "(Hvalue Hw)"). iIntros (item) "H".
        iDestruct "H" as (ready Hvalue) "[[Hvalue Hv] Hw]". destruct item as [v|err].
        * iPoseProof (run_insert d k v (units more) (entries_code more d)
            (entries m replace ops (both action <$> more) d) ready
            with "Hsvc Hset IH Hmore Hd Hk Hv Hw") as "H".
          iApply (run_wand with "H"). iIntros (out) "H".
          iDestruct "H" as (after Hinsert) "[[Hrest Hout] Hw]".
          iExists after. iFrame. iPureIntro. exists (Returned k),mid. split; first done.
          exists (Returned v),ready. split; first done. by rewrite units_map.
        * iPoseProof (run_fail (units more) [k;d] err ready with "Hsvc Hmore [Hk Hd] Hw")
            as "H"; first by iFrame.
          iApply (run_wand with "H"). iIntros (out) "H".
          iDestruct "H" as (after Hfail) "[[Hrest Hout] Hw]".
          iExists after. iFrame. iPureIntro. exists (Returned k),mid. split; first done.
          exists (Raised err),ready. split; first done. by rewrite units_map.
      + iPoseProof (run_fail (value :: units more) [d] err mid with "Hsvc Hjobs [Hd] Hw")
          as "H"; first by iFrame.
        iApply (run_wand with "H"). iIntros (out) "H".
        iDestruct "H" as (after Hfail) "[[Hrest Hout] Hw]".
        iExists after. iFrame. iPureIntro. exists (Raised err),mid. split; first done.
        by rewrite units_map.
  Qed.

  Theorem prepare_dict jobs :
    drain -∗ spec -∗ prepared runtime hold jobs -∗ ready runtime hold (grouped jobs).
  Proof.
    iIntros "#Hsvc (#Hnew & #Hset & #Hreport) Hjobs" (w) "Hw".
    rewrite /grouped /ready /run_effect /= /dict_code /dict_ops /dictionary !pairs_map.
    destruct (pairs jobs) as [ps|] eqn:Hps.
    - iApply (run_wand with "(Hnew Hw)"). iIntros (initial) "H".
      iDestruct "H" as (mid Ha) "[Hd Hw]". destruct initial as [d|err].
      + have Hjobs : units ps = jobs := units_pairs _ _ Hps.
        iEval (rewrite -Hjobs) in "Hjobs". rewrite -Hjobs.
        iPoseProof (run_entries ps d mid with "Hsvc Hset Hjobs Hd Hw") as "H".
        iApply (run_wand with "H"). iIntros (out) "H".
        iDestruct "H" as (after Hentries) "H". iExists after. iFrame.
        iPureIntro. by exists (Returned d),mid.
      + iPoseProof (run_fail jobs [] err mid with "Hsvc Hjobs [] Hw") as "H"; first done.
        iApply (run_wand with "H"). iIntros (out) "H".
        iDestruct "H" as (after Hfail) "H". iExists after. iFrame.
        iPureIntro. by exists (Raised err),mid.
    - iApply (run_wand with "(Hreport Hw)"). iIntros (err) "H".
      iDestruct "H" as (mid Hbad) "Hw".
      iPoseProof (run_fail jobs [] err mid with "Hsvc Hjobs [] Hw") as "H"; first done.
      iApply (run_wand with "H"). iIntros (out) "H".
      iDestruct "H" as (after Hfail) "H". iExists after. iFrame.
      iPureIntro. by exists err,mid.
  Qed.
End Dictionary.
