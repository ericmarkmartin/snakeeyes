From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Indexed SequenceStorage
  GraphCollection GraphCollectionAPI GraphIndex GraphList GraphListEdit GraphListRelease.
From SnakeEyes.Iris Require Import Contract Effects Array Ownership GraphHandles
  GraphIndicator GraphCollection GraphCollectionDrop GraphList GraphListAccess GraphListEdit
  GraphListAPI Realization Argument RealizeEffects.

Section Lists.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_varG Σ (option Id), !ghost_varG Σ (queue_state Id)}.
  Variable cfg : collection_config Id.
  Variable γ : object_names.
  Variable η δ ζ : gname.
  Local Notation state := (queue_state Id).
  Local Notation table := (storage cfg).
  Local Notation loan := (graph_handle γ).
  Local Notation hold := (root γ).
  Local Notation state_at := (managed cfg γ η δ ζ).
  Local Notation active := (GraphList.runtime cfg γ η δ ζ).
  Local Notation args := (Id * Z * Id)%type.
  Local Notation reply := (api_result unit Id).
  Local Notation handler := (binding Σ Id unit).
  Implicit Types (w after : state) (rs : gmultiset Id) (x y : Id)
    (i : Z) (xs : list Id) (h : sequence_header Id).

  (* The state is closed around the new row before invoking user code.
     All other permissions and external roots survive unchanged. *)
  Definition transfer : binding Σ args (bool * Id).
  Proof.
    refine {| run := λ a Φ, (∃ w rs h xs,
      let d := detached xs a.1.2 a.2 in
      let mid := before_drop w a.1.1 h xs a.1.2 a.2 in
      ⌜row w a.1.1 h xs⌝ ∗ state_at w (rs ⊎ {[+ a.2 +]}) None ∗ hold a.2 ∗
      (state_at mid (rs ⊎ {[+ d.2 +]}) None -∗ hold d.2 -∗ Φ d))%I |}.
    iIntros (a Φ Ψ) "H Hk". iDestruct "H" as (w rs h xs Hrow) "(Hw & Hy & H)".
    iExists w,rs,h,xs. iFrame. iSplit; first done.
    iIntros "Hw Hy". iApply "Hk". by iApply ("H" with "Hw Hy").
  Defined.

  Lemma realize_transfer : realizable transfer.
  Proof.
    iIntros ([[x i] y] Φ) "H". iDestruct "H" as (w rs h xs Hrow) "(Hw & Hy & H)".
    cbn [fst snd] in Hrow. iEval (cbn [fst snd]) in "H".
    iEval (rewrite /before_drop /detached) in "H".
    destruct (at_index xs i) as [old|] eqn:Hi.
    - iMod (swap cfg γ η δ ζ w rs x h xs i old y Hrow Hi with "Hw Hy") as "[Hw Hold]".
      iModIntro. iExists (true,old). by iApply ("H" with "Hw Hold").
    - iModIntro. iExists (false,y). by iApply ("H" with "Hw Hy").
  Qed.

  Variable reserve : index_reserve cfg.
  Local Notation exc := (index_id reserve).
  Local Notation answer := (status cfg reserve).

  Definition finish : binding Σ bool reply.
  Proof.
    refine {| run := λ (ok : bool) Φ, if ok then Φ (answer true)
      else run (graph_raise γ δ) (Some exc) (λ _, Φ (answer false)) |}.
    iIntros ([] Φ Ψ) "H Hk"; first by iApply "Hk".
    iApply (run_wand with "H"). iIntros (_) "H". by iApply "Hk".
  Defined.

  Lemma realize_finish : realizable finish.
  Proof.
    iIntros ([] Φ) "H"; first by iExists (answer true).
    iMod (realize_raise γ δ _ _ with "H") as (_) "H". by iExists (answer false).
  Qed.

  Lemma run_finish w rs ok :
    state_at w rs None -∗
    run finish ok (λ out, ⌜out = answer ok⌝ ∗ state_at w rs (pending out))%I.
  Proof.
    iIntros "Hw". destruct ok; first by iFrame.
    iDestruct (GraphList.sound cfg γ η δ ζ w rs None with "Hw") as %[Hsafe _].
    iDestruct "Hw" as "[Hw Hd]".
    iPoseProof (install_error cfg γ η δ ζ rs w exc (index_live reserve w Hsafe)
      with "Hw") as "H".
    iApply (run_wand (graph_raise γ δ) with "H"). iIntros (_) "Hw". by iFrame.
  Qed.

  (* A release handler can inspect the new list and reenter the
     runtime. The optional refinement tracks which effect was chosen
     as a function of the remaining roots. *)
  Definition drops (R : gmultiset Id -> Id -> state -> state -> Prop) (drop : handler) :=
    (□ ∀ w rs x, state_at w (rs ⊎ {[+ x +]}) None -∗ hold x -∗
      run drop x (λ _, ∃ after,
        ⌜release_item table x w after /\ R rs x w after⌝ ∗ state_at after rs None))%I.

  Definition replace (drop : handler) : binding Σ args reply.
  Proof.
    refine {| run := λ a Φ, run transfer a (λ d, run drop d.2 (λ _, run finish d.1 Φ)) |}.
    iIntros (a Φ Ψ) "H Hk".
    iApply (run_wand transfer with "H"). iIntros (d) "H".
    iApply (run_wand drop with "H"). iIntros (_) "H". by iApply (run_wand with "H Hk").
  Defined.

  Lemma realize_replace drop : realizable drop -> realizable (replace drop).
  Proof.
    iIntros (Hdrop a Φ) "H". iMod (realize_transfer _ _ with "H") as (d) "H".
    iMod (Hdrop _ _ with "H") as (_) "H". by iApply (realize_finish d.1).
  Qed.

  Lemma run_replace R drop w rs x h xs i y :
    row w x h xs ->
    let d := detached xs i y in
    let mid := before_drop w x h xs i y in
    drops R drop -∗ state_at w (rs ⊎ {[+ y +]}) None -∗ hold y -∗
    run (replace drop) (x,i,y) (λ out, ∃ after,
      ⌜list_replace table x xs w i y out after /\ out = answer d.1 /\
        R rs d.2 mid after⌝ ∗ state_at after rs (pending out))%I.
  Proof.
    iIntros (Hrow d mid) "#Hdrop Hw Hy".
    iDestruct (GraphList.sound cfg γ η δ ζ _ _ _ with "Hw") as %(_ & Hok & Hclosed).
    have Hxs := published_items_live _ _ _ _ _ Hclosed (Hok _ _ _ Hrow).
    iDestruct (input_valid cfg γ η δ ζ _ _ (Replace i y) with "Hw Hy") as %Hy.
    iExists w,rs,h,xs. iFrame. iSplit; first done.
    iIntros "Hw Hroot".
    iApply (run_wand drop with "(Hdrop Hw Hroot)"). iIntros (_) "H".
    iDestruct "H" as (after [Hrelease HR]) "Hw".
    iPoseProof (run_finish after rs d.1 with "Hw") as "H".
    iApply (run_wand finish with "H").
    iIntros (out) "[%Hout Hw]". iExists after. iFrame. iPureIntro.
    split; last done. by apply (staged cfg reserve _ _ _ _ _ _ _ _ Hrow Hxs Hy).
  Qed.

  Lemma set_contract R drop :
    drops R drop -∗ list_set_spec table active loan (@eq Z) (retained_handle γ) (replace drop).
  Proof.
    iIntros "#Hdrop !>" (p i q xs x y w n -> Hxs) "[-> Hx] Hy Hw".
    iDestruct (reference_exact with "Hy") as "[%Hy Hy]". injection Hy as ->.
    iDestruct "Hw" as (rs) "Hw".
    iDestruct (list_row cfg γ η δ ζ w rs None x xs Hxs with "Hw") as %[h Hrow].
    iDestruct (steal cfg γ η δ ζ _ _ _ with "Hw Hy") as %Heq.
    cbn [id] in Heq.
    iAssert (state_at w ((rs ∖ {[+ y +]}) ⊎ {[+ y +]}) None) with "[Hw]" as "Hw".
    { by rewrite Heq. }
    iPoseProof (run_replace R drop w (rs ∖ {[+ y +]}) x h xs n y Hrow with "Hdrop Hw Hy") as "H".
    iApply (run_wand (replace drop) with "H"). iIntros (out) "H".
    iDestruct "H" as (after [Hstep _]) "Hw". iExists after.
    iSplit; first done. iSplitL "Hx"; first by iFrame. by iExists _.
  Qed.

  (* The original deferred behavior remains a possible resource-safe
     implementation of the handler. *)
  Definition postpone := reindex_binding (graph_drop γ) (@Some Id).

  Lemma realize_postpone : realizable postpone.
  Proof. apply realize_reindex, realize_drop. Qed.

  Lemma postponed (profile : edit_profile cfg) :
    ⊢ drops (λ _ _ w after, after = w) postpone.
  Proof.
    iIntros "!>" (w rs x) "[Hw Hd] Hx".
    iPoseProof (GraphCollectionDrop.drop cfg γ η δ ζ w (rs ⊎ {[+ x +]}) None x
      with "Hw Hx") as "H".
    iApply (run_wand (graph_drop γ) with "H"). iIntros (_) "Hw".
    replace ((rs ⊎ {[+ x +]}) ∖ {[+ x +]}) with rs by multiset_solver.
    iExists w. iFrame. iPureIntro. split; last done. split; first done.
    exact (GraphListEdit.deferred profile _ _).
  Qed.
End Lists.
