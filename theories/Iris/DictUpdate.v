From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects OnError Number Mutation HashProbe DictUpdate.
From SnakeEyes.Iris Require Import Contract Effects Publication ItemCalls WriteLoan
  LengthConversion ReleaseAll HashProbe.

Section Implementation.
  Context {Σ : gFunctors} {W O P E : Type} {maximum : Z} `{EqDecision O}.
  Variable m : update_model W O P E maximum.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation valid := (writable m).
  Local Notation table := (probes m).
  Local Notation hash := (hash_value maximum).
  Local Notation dest := (destination O E maximum).
  Local Notation arg := (O * option O * O)%type.
  Local Notation status := (api_result unit E).
  Local Notation visit := (binding Σ arg dest).
  Local Notation store := (binding Σ (arg * dest) status).
  Local Notation probing := (binding Σ (O * O * hash) (api_result (option (O * O)) E)).

  Definition empty_spec (check : binding Σ O bool) : iProp Σ :=
    (□ ∀ x w, ⌜valid w x⌝ -∗ hold x -∗ runtime w None -∗
      run check x (λ b, ⌜b = empty_keys m w x⌝ ∗ hold x ∗ runtime w None))%I.

  Definition shortcut_binding (check : binding Σ O bool) : binding Σ (O * option O) bool.
  Proof.
    refine {| run := λ a Φ,
      match a.2 with Some _ => run check a.1 Φ | None => Φ false end |}.
    iIntros ([x [v|]] Φ Ψ) "H Hk"; [by iApply (run_wand with "H Hk")|by iApply "Hk"].
  Defined.

  Lemma run_shortcut check x value w :
    valid w x -> empty_spec check -∗ hold x -∗ runtime w None -∗
    run (shortcut_binding check) (x,value)
      (λ b, ⌜b = shortcut m x value w⌝ ∗ hold x ∗ runtime w None)%I.
  Proof.
    iIntros (Hvalid) "#Hcheck Hx Hw". destruct value.
    - by iApply ("Hcheck" with "[//] Hx Hw").
    - by iFrame.
  Qed.

  Definition search_binding (hash_key : binding Σ O (api_result hash E))
      (check : binding Σ O bool) (find : probing)
      : visit.
  Proof.
    refine {| run := λ a Φ, run hash_key a.2 (λ raw,
      match raw with
      | Raised e => Φ (HashFailed e)
      | Returned h => run (shortcut_binding check) a.1 (λ b,
          if b then Φ (EmptyKeys h)
          else run find (a.1.1,a.2,h) (λ result, Φ (Probed h result)))
      end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand hash_key with "H").
    iIntros ([h|e]) "H"; last by iApply "Hk".
    iApply (run_wand (shortcut_binding check) with "H"). iIntros ([]) "H".
    - by iApply "Hk".
    - iApply (run_wand find with "H"). iIntros (result) "H". by iApply "Hk".
  Defined.

  Definition search_spec (entry : visit) : iProp Σ :=
    (□ ∀ x key value w, ⌜valid w x⌝ -∗ hold x -∗ hold key -∗ runtime w None -∗
      run entry (x,value,key) (λ d, ∃ mid, ⌜search m x key value w d mid⌝ ∗
        hold x ∗ hold key ∗ runtime mid (search_error d)))%I.

  Lemma implement_search hash_key check find :
    hash_safe table valid ->
    unary_spec runtime (logical_handle hold) (compute_hash table) hash_key -∗
    empty_spec check -∗ known_spec table Dictionary runtime hold valid find -∗
    search_spec (search_binding hash_key check find).
  Proof.
    intros Hsafe. iIntros "#Hhash #Hcheck #Hfind !>" (x key value w Hvalid) "Hx Hk Hw".
    iApply (run_unary _ _ _ hash_key key key w with "Hhash [Hk] Hw"); first by iFrame.
    iIntros (raw ready Hhash) "[_ Hk] Hw". destruct raw as [h|e]; last first.
    { iExists ready. by iFrame. }
    have Hready := Hsafe _ _ _ _ _ Hvalid Hhash.
    iPoseProof (run_shortcut check x value ready Hready with "Hcheck Hx Hw") as "H".
    iApply (run_wand (shortcut_binding check) with "H"). iIntros (b) "(-> & Hx & Hw)".
    destruct (shortcut m x value ready) eqn:Hshortcut.
    - iExists ready. by iFrame.
    - iPoseProof ("Hfind" $! x key h ready with "[//] Hx Hk Hw") as "H".
      iApply (run_wand find with "H"). iIntros (result) "H".
      iDestruct "H" as (mid Hprobe) "[[Hx Hk] Hw]". iExists mid.
      iFrame. iPureIntro. by exists ready.
  Qed.

  (* The caller's references stay separate. Only setting a value
     creates the extra references consumed by insertdict. *)
  Definition retained (key : O) (value : option O) : iProp Σ :=
    match value with Some v => (hold key ∗ hold v)%I | None => emp%I end.
  Definition dropping (items : list O) : iProp Σ := ([∗ list] k ∈ items, hold k)%I.

  Definition retain_spec (take : binding Σ (O * O) unit) : iProp Σ :=
    (□ ∀ key v w, hold key -∗ hold v -∗ runtime w None -∗
      run take (key,v) (λ _, ∃ ready, ⌜retain_pair m key v w ready⌝ ∗
        hold key ∗ hold v ∗ retained key (Some v) ∗ runtime ready None))%I.

  Definition reached x key value d w :=
    exists start, valid start x /\ search m x key value start d w.

  Definition addable x key v h w :=
    reached x key (Some v) (EmptyKeys h) w \/
    reached x key (Some v) (Probed h (Returned None)) w.

  Definition add_spec (insert : binding Σ (O * O * O * hash) status) : iProp Σ :=
    (□ ∀ x key v h w, ⌜addable x key v h w⌝ -∗ hold x -∗
      retained key (Some v) -∗ runtime w None -∗
      run_effect runtime insert (x,key,v,h) (add_entry m x key v h) w
        (λ out _, hold x ∗ match out with
         | Returned _ => emp | Raised _ => retained key (Some v) end))%I.

  Definition missing_spec (reject_key : binding Σ O status) : iProp Σ :=
    (□ ∀ key w, hold key -∗ runtime w None -∗
      run_effect runtime reject_key key (reject (missing_key m key)) w (λ _ _, hold key))%I.

  Definition changed_refs (value : option O) resident old : iProp Σ :=
    match value with Some _ => hold old | None => (hold resident ∗ hold old)%I end.

  Definition change_spec (replace : binding Σ (O * O * O * option O) unit) : iProp Σ :=
    (□ ∀ x resident old value w, ⌜valid w x⌝ -∗
      ⌜active_pair (contents table Dictionary w x) (resident,old)⌝ -∗
      hold x -∗ OperatorPhase.accepted_ref hold value -∗ runtime w None -∗
      run replace (x,resident,old,value) (λ _, ∃ installed,
        ⌜change m x value resident old w installed⌝ ∗
        hold x ∗ changed_refs value resident old ∗ runtime installed None))%I.

  Definition commit_binding (insert : binding Σ (O * O * O * hash) status)
      (reject_key : binding Σ O status)
      (replace : binding Σ (O * O * O * option O) unit) : store.
  Proof.
    refine {| run := λ a Φ, let '(x,value,key,d) := a in
      match d with
      | HashFailed e | Probed _ (Raised e) => Φ (Raised e)
      | EmptyKeys h | Probed h (Returned None) =>
          match value with
          | Some v => run insert (x,key,v,h) Φ
          | None => run reject_key key Φ
          end
      | Probed _ (Returned (Some (resident,old))) =>
          run replace (x,resident,old,value) (λ _, Φ (Returned tt))
      end |}.
    iIntros ([[[x value] key] [e|h|h [[[resident old]|]|err]]] Φ Ψ) "H Hk";
      try by iApply "Hk".
    - destruct value; by iApply (run_wand with "H Hk").
    - iApply (run_wand replace with "H"). iIntros (u) "H". by iApply "Hk".
    - destruct value; by iApply (run_wand with "H Hk").
  Defined.

  Definition commit_spec (entry : store) : iProp Σ :=
    (□ ∀ x key value d w, ⌜reached x key value d w⌝ -∗
      hold x -∗ hold key -∗ retained key value -∗ runtime w (search_error d) -∗
      run_effect runtime entry (x,value,key,d) (commit m x key value d) w
        (λ out _, hold x ∗ hold key ∗ dropping (releases key value d out)))%I.

  Lemma hit_current x key value h resident old w :
    hash_safe table valid ->
    collision_safe table Dictionary x key valid ->
    reached x key value (Probed h (Returned (Some (resident,old)))) w ->
    valid w x /\ active_pair (contents table Dictionary w x) (resident,old).
  Proof.
    intros Hhash Hsafe (start & Hstart & Hsearch). split; last by eapply search_hit.
    destruct Hsearch as (ready & Hcomputed & _ & Hfound).
    exact (probe_safe table Dictionary x key valid h _ _ _ _ Hsafe Hfound
      (Hhash _ _ _ _ _ Hstart Hcomputed)).
  Qed.

  Lemma implement_commit insert reject_key replace :
    hash_safe table valid ->
    (∀ x key, collision_safe table Dictionary x key valid) ->
    add_spec insert -∗ missing_spec reject_key -∗ change_spec replace -∗
    commit_spec (commit_binding insert reject_key replace).
  Proof.
    intros Hhash Hsafe.
    iIntros "#Hadd #Hmiss #Hchange !>" (x key value d w Hreached) "Hx Hk Hextra Hw".
    destruct d as [e|h|h [[[resident old]|]|err]].
    - iExists w. iFrame "Hx Hk Hw". iSplit; first done.
      destruct value; last done. iDestruct "Hextra" as "[Hkey Hv]". by iFrame.
    - destruct value as [v|]; last first.
      { destruct Hreached as (start & _ & _ & Hempty). discriminate. }
      iPoseProof ("Hadd" $! x key v h w with "[] Hx Hextra Hw") as "H"; first by iLeft.
      iApply (run_wand insert with "H"). iIntros (out) "H".
      iDestruct "H" as (installed Hstore) "[[Hx Hrefs] Hw]".
      iExists installed. iFrame "Hx Hk Hw". iSplit; first done.
      destruct out; first done. iDestruct "Hrefs" as "[Hkey Hv]". by iFrame.
    - destruct (hit_current _ _ _ _ _ _ _ Hhash (Hsafe x key) Hreached) as [Hvalid Hlive].
      iAssert (OperatorPhase.accepted_ref hold value ∗
        match value with Some _ => hold key | None => emp end)%I with "[Hextra]" as "[Hv Hextra]".
      { destruct value; last done. iDestruct "Hextra" as "[Hkey Hv]". by iFrame. }
      iPoseProof ("Hchange" $! x resident old value w with "[//] [//] Hx Hv Hw") as "H".
      iApply (run_wand replace with "H"). iIntros (u) "H".
      iDestruct "H" as (installed Hstore) "(Hx & Hrefs & Hw)".
      iExists installed. iFrame "Hx Hk Hw". iSplit; first done.
      destruct value; first by iFrame.
      iDestruct "Hrefs" as "[Hr Hold]". by iFrame.
    - destruct value as [v|].
      + iPoseProof ("Hadd" $! x key v h w with "[] Hx Hextra Hw") as "H"; first by iRight.
        iApply (run_wand insert with "H"). iIntros (out) "H".
        iDestruct "H" as (installed Hstore) "[[Hx Hrefs] Hw]".
        iExists installed. iFrame "Hx Hk Hw". iSplit; first done.
        destruct out as [u|e]; first done.
        iDestruct "Hrefs" as "[Hkey Hv]". by iFrame.
      + iApply (run_wand reject_key with "(Hmiss Hk Hw)"). iIntros (out) "H".
        iDestruct "H" as (installed Hstore) "[Hk Hw]".
        iExists installed. iFrame "Hx Hk Hw". iSplit; first done.
        by destruct out.
    - iExists w. iFrame "Hx Hk Hw". iSplit; first done.
      destruct value; last done. iDestruct "Hextra" as "[Hkey Hv]". by iFrame.
  Qed.

  Definition prepare_binding (take : binding Σ (O * O) unit)
      : binding Σ (O * option O) unit.
  Proof.
    refine {| run := λ a Φ, match a.2 with
      | Some v => run take (a.1,v) Φ
      | None => Φ tt
      end |}.
    iIntros ([key [v|]] Φ Ψ) "H Hk"; [by iApply (run_wand with "H Hk")|by iApply "Hk"].
  Defined.

  Lemma run_prepare take key value w :
    retain_spec take -∗ hold key -∗ OperatorPhase.accepted_ref hold value -∗ runtime w None -∗
    run (prepare_binding take) (key,value) (λ _, ∃ ready,
      ⌜prepare m key value w ready⌝ ∗ hold key ∗ OperatorPhase.accepted_ref hold value ∗
      retained key value ∗ runtime ready None)%I.
  Proof.
    iIntros "#Htake Hk Hv Hw". destruct value.
    - by iApply ("Htake" with "Hk Hv Hw").
    - iExists w. by iFrame.
  Qed.

  Definition update_binding (take : binding Σ (O * O) unit)
      (inspect : visit) (install : store) (drop : binding Σ O unit) : binding Σ arg status.
  Proof.
    refine {| run := λ a Φ, run (prepare_binding take) (a.2,a.1.2) (λ _,
      run inspect a (λ d, run install (a,d) (λ out,
        run (drain_binding drop) (releases a.2 a.1.2 d out) (λ _, Φ out)))) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand (prepare_binding take) with "H").
    iIntros (u) "H". iApply (run_wand inspect with "H").
    iIntros (d) "H". iApply (run_wand install with "H").
    iIntros (out) "H". iApply (run_wand (drain_binding drop) with "H").
    iIntros (u') "H". by iApply "Hk".
  Defined.

  Definition retain_safe :=
    ∀ x key v w ready, valid w x -> retain_pair m key v w ready -> valid ready x.

  (* On success the table consumes either both incoming references or
     just the value. On either exit all remaining strong references
     are released before handing the original loans back to the caller. *)
  Lemma implement_update base take inspect install drop :
    retain_safe ->
    retain_spec take -∗ search_spec inspect -∗ commit_spec install -∗
    drop_value_spec runtime hold (release m) drop -∗
    write_entry_spec (dictionary_writes m base) DictWrite runtime hold
      (update_binding take inspect install drop).
  Proof.
    intros Hsafe.
    iIntros "#Htake #Hinspect #Hinstall #Hdrop !>" ([x value] key w Hvalid) "[Hx Hv] Hk Hw".
    change (valid w x) in Hvalid.
    iPoseProof (run_prepare take key value w with "Htake Hk Hv Hw") as "H".
    iApply (run_wand (prepare_binding take) with "H"). iIntros (u) "H".
    iDestruct "H" as (ready Hprepare) "(Hk & Hv & Hextra & Hw)".
    have Hready : valid ready x.
    { destruct value as [v|].
      - exact (Hsafe _ _ _ _ _ Hvalid Hprepare).
      - change (ready = w) in Hprepare. by subst. }
    iPoseProof ("Hinspect" $! x key value ready with "[//] Hx Hk Hw") as "H".
    iApply (run_wand inspect with "H"). iIntros (d) "H".
    iDestruct "H" as (mid Hsearch) "(Hx & Hk & Hw)".
    iPoseProof ("Hinstall" $! x key value d mid with "[] Hx Hk Hextra Hw") as "H".
    { iPureIntro. by exists ready. }
    iApply (run_wand install with "H"). iIntros (out) "H".
    iDestruct "H" as (installed Hcommit) "[(Hx & Hk & Hdrops) Hw]".
    iPoseProof (run_release_all runtime hold (release m) drop
      (releases key value d out) (pending out) installed with "Hdrop Hdrops Hw") as "H".
    iApply (run_wand (drain_binding drop) with "H"). iIntros (u') "H".
    iDestruct "H" as (after Hrelease) "Hw". iExists after. iFrame.
    iPureIntro. apply dict_write_exact. by exists ready,d,mid,installed.
  Qed.
End Implementation.
