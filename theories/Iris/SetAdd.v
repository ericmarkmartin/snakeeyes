From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Number Mutation HashProbe SetInsertion SetAdd.
From SnakeEyes.Iris Require Import Contract Effects Publication Loan LengthConversion HashProbe
  TableLookup Mutation SetInsertion.

Section Implementation.
  Context {Σ : gFunctors} {W O P E : Type} {maximum : Z} `{EqDecision O}.
  Variable m : probe_protocol W O P E maximum.
  Variable backend : set_backend W O E.
  Variable data : table_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation hash := (hash_value maximum).
  Local Notation valid := (mutable_set data).
  Local Notation table w x := (contents m SetTable w x).
  Local Notation args := (O * O * hash)%type.
  Local Notation dest := (api_result (option set_slot) E).
  Local Notation status := (api_result unit E).
  Local Notation searcher := (binding Σ args dest).
  Local Notation store := (binding Σ (args * dest) status).
  Local Notation safe := (∀ x key, collision_safe m SetTable x key valid).

  (* The long-lived caller reference and the temporary insertion
     reference are separate, even when an equal key already exists. *)
  Definition retain_spec (take : binding Σ O unit) : iProp Σ :=
    (□ ∀ key w, hold key -∗ runtime w None -∗
      run take key (λ _, hold key ∗ hold key ∗ runtime w None))%I.

  Definition publish_spec (link : binding Σ (args * set_slot) (option Z)) : iProp Σ :=
    (□ ∀ x key h slot w, ⌜valid w x⌝ -∗ ⌜available (table w x) slot⌝ -∗
      hold x -∗ hold key -∗ runtime w None -∗
      run link (x,key,h,slot) (λ req, ∃ after, ⌜publish m backend x key h slot w req after⌝ ∗
        hold x ∗ runtime after None))%I.

  Definition resize_spec (grow : binding Σ (O * Z) status) : iProp Σ :=
    (□ ∀ x key h slot before n w, ⌜valid before x⌝ -∗
      ⌜publish m backend x key h slot before (Some n) w⌝ -∗ hold x -∗ runtime w None -∗
      run_effect runtime grow (x,n) (resize backend x n) w (λ _ _, hold x))%I.

  Definition commit_binding (link : binding Σ (args * set_slot) (option Z))
      (grow : binding Σ (O * Z) status) (drop : binding Σ O unit) : store.
  Proof.
    refine {| run := λ a Φ, match a.2 with
    | Returned (Some slot) => run link (a.1,slot) (λ req, match req with
        | Some n => run grow (a.1.1.1,n) Φ
        | None => Φ (Returned tt)
        end)
    | Returned None => run drop a.1.1.2 (λ _, Φ (Returned tt))
    | Raised e => run drop a.1.1.2 (λ _, Φ (Raised e))
    end |}.
    iIntros ([a [[slot|]|e]] Φ Ψ) "H Hk".
    - iApply (run_wand link with "H"). iIntros ([n|]) "H".
      + by iApply (run_wand grow with "H Hk").
      + by iApply "Hk".
    - iApply (run_wand drop with "H"). iIntros (_) "H". by iApply "Hk".
    - iApply (run_wand drop with "H"). iIntros (_) "H". by iApply "Hk".
  Defined.

  Definition commit_spec (entry : store) : iProp Σ :=
    (□ ∀ x key h before d w, ⌜valid before x⌝ -∗ ⌜search m x key h before d w⌝ -∗
      hold x -∗ hold key -∗ runtime w (pending d) -∗
      run_effect runtime entry (x,key,h,d) (commit m backend x key h d) w (λ _ _, hold x))%I.

  Lemma implement_commit link grow drop :
    safe -> publish_spec link -∗ resize_spec grow -∗
    drop_value_spec runtime hold (release_key m) drop -∗
    commit_spec (commit_binding link grow drop).
  Proof.
    intros Hsafe. iIntros "#Hlink #Hgrow #Hdrop !>" (x key h before d w Hvalid Hsearch) "Hx Hk Hw".
    destruct d as [[slot|]|e].
    - have [Hcurrent Hslot] :=
        search_free m x key h valid before slot w (Hsafe x key) Hvalid Hsearch.
      iPoseProof ("Hlink" $! x key h slot w with "[//] [//] Hx Hk Hw") as "H".
      iApply (run_wand link with "H"). iIntros (req) "H".
      iDestruct "H" as (mid Hpublish) "[Hx Hw]". destruct req as [n|].
      + iPoseProof ("Hgrow" $! x key h slot w n mid with "[//] [//] Hx Hw") as "H".
        iApply (run_wand grow with "H"). iIntros (out) "H".
        iDestruct "H" as (after Hresize) "[Hx Hw]". iExists after. iFrame.
        iPureIntro. by exists (Some n),mid.
      + iExists mid. iFrame. iPureIntro. by exists None,mid.
    - iApply (run_wand drop with "(Hdrop Hk Hw)"). iIntros (_) "H".
      iDestruct "H" as (after Hdrop) "Hw". iExists after. by iFrame.
    - iApply (run_wand drop with "(Hdrop Hk Hw)"). iIntros (_) "H".
      iDestruct "H" as (after Hdrop) "Hw". iExists after. by iFrame.
  Qed.

  Definition add_binding (compute : binding Σ O (api_result hash E))
      (take : binding Σ O unit) (find : searcher) (install : store) : binding Σ (O * O) status.
  Proof.
    refine {| run := λ a Φ, run compute a.2 (λ out, match out with
    | Raised e => Φ (Raised e)
    | Returned h => run take a.2 (λ _, run find (a,h)
        (λ d, run install (a,h,d) Φ))
    end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand compute with "H").
    iIntros ([h|e]) "H"; last by iApply "Hk".
    iApply (run_wand take with "H"). iIntros (_) "H".
    iApply (run_wand find with "H"). iIntros (d) "H". by iApply (run_wand install with "H Hk").
  Defined.

  (* A backend that materializes a physical row can use the actual
     hash result and the search trace to justify the write. Its table
     need not support arbitrary hashes or unreachable vacancies. *)
  Definition reachable_commit_spec (entry : store) : iProp Σ :=
    (□ ∀ x key h start before d w, ⌜valid start x⌝ -∗
      ⌜compute_hash m key start (Returned h) before⌝ -∗ ⌜valid before x⌝ -∗
      ⌜search m x key h before d w⌝ -∗
      hold x -∗ hold key -∗ runtime w (pending d) -∗
      run_effect runtime entry (x,key,h,d) (commit m backend x key h d) w (λ _ _, hold x))%I.

  Lemma commit_reachable install : commit_spec install -∗ reachable_commit_spec install.
  Proof.
    iIntros "#Hcommit !>" (x key h start before d w _ _ Hvalid Hsearch) "Hx Hkey Hw".
    by iApply ("Hcommit" $! x key h before d w with "[//] [//] Hx Hkey Hw").
  Qed.

  Lemma implement_reachable_add compute take find install :
    hash_safe m valid -> unary_spec runtime (logical_handle hold) (compute_hash m) compute -∗
    retain_spec take -∗ search_spec m runtime hold valid find -∗ reachable_commit_spec install -∗
    table_spec runtime hold valid (insert m backend) (add_binding compute take find install).
  Proof.
    intros Hsafe. iIntros "#Hcompute #Htake #Hfind #Hinstall !>" (x key w Hvalid) "Hx Hk Hw".
    iApply (run_unary _ _ _ compute key key w with "Hcompute [Hk] Hw"); first by iFrame.
    iIntros (raw before Hhash) "[_ Hk] Hw".
    destruct raw as [h|e]; last first.
    { iExists before. iFrame. iPureIntro. by exists (Raised e),before. }
    have Hcurrent := Hsafe _ _ _ _ _ Hvalid Hhash.
    iApply (run_wand take with "(Htake Hk Hw)"). iIntros (_) "(Hk & Htemp & Hw)".
    iPoseProof ("Hfind" $! (x,key,h) before with "[//] [Hx Hk] Hw") as "H"; first by iFrame.
    iApply (run_wand find with "H"). iIntros (d) "H".
    iDestruct "H" as (mid Hsearch) "[[Hx Hk] Hw]".
    iPoseProof ("Hinstall" $! x key h w before d mid with "[//] [//] [//] [//] Hx Htemp Hw") as "H".
    iApply (run_wand install with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hcommit) "[Hx Hw]". iExists after. iFrame.
    iPureIntro. exists (Returned h),before. split; first done. by exists d,mid.
  Qed.

  Lemma implement_add compute take find install :
    hash_safe m valid -> unary_spec runtime (logical_handle hold) (compute_hash m) compute -∗
    retain_spec take -∗ search_spec m runtime hold valid find -∗ commit_spec install -∗
    table_spec runtime hold valid (insert m backend) (add_binding compute take find install).
  Proof.
    iIntros (Hsafe) "#Hcompute #Htake #Hfind #Hinstall".
    iApply (implement_reachable_add _ _ _ _ Hsafe with "Hcompute Htake Hfind").
    by iApply (commit_reachable with "Hinstall").
  Qed.

  Context {H : Type}.
  Variable receive : H -> O -> iProp Σ.

  Lemma export_add resolve entry :
    loan_spec runtime receive hold resolve -∗
    table_spec runtime hold valid (insert m backend) entry -∗
    set_add_spec runtime receive (inserting m backend data)
      (loan_binding (pair_binding resolve resolve) entry).
  Proof.
    iIntros "#Hresolve #Hentry !>" (p q x key w Hvalid) "Hp Hq Hw".
    iPoseProof (loan_pair runtime receive hold receive hold resolve resolve
      with "Hresolve Hresolve") as "#Hpair".
    iPoseProof ("Hpair" $! (p,q) (x,key) w with "[Hp Hq] Hw") as "H"; first by iFrame.
    iApply (run_wand (pair_binding resolve resolve) with "H").
    iIntros (args) "(-> & [Hx Hkey] & Hclose & Hw)".
    iApply (run_wand entry with "(Hentry [//] Hx Hkey Hw)"). iIntros (out) "H".
    iDestruct "H" as (after Hcall) "[Hrefs Hw]".
    iExists after. iFrame. iSplit; first done. by iApply "Hclose".
  Qed.
End Implementation.
