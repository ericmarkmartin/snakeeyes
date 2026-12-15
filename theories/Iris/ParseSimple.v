From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Indexed ParseArgs ParseUnits ParseSimple.
From SnakeEyes.Iris Require Import Contract ParseUnits.

Section Simple.
  Context {Σ : gFunctors} {H D Y E : Type}.
  Variable get : binding Σ (D * H) (api_result Y E).

  Definition keep_binding : binding Σ (D * H) (api_result (Y * bool) E).
  Proof.
    refine {| run := λ a Q, run get a (λ out, Q (keep out)) |}.
    iIntros (a Q R) "H Hk". iApply (run_wand with "H").
    iIntros (out) "H". by iApply "Hk".
  Defined.

  Definition no_cleanup : binding Σ D unit.
  Proof.
    refine {| run := λ _ Q, Q tt |}. iIntros (a Q R) "H Hk". by iApply "Hk".
  Defined.

  Context {W O A F : Type}.
  Variable args : parser W O E.
  Variable spell : A -> text.
  Variable step : A -> O -> effect W Y E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable slot : A -> D -> cell_state Y -> iProp Σ.
  Variable name : F -> text -> iProp Σ.
  Local Notation model := (simple args spell step).
  Local Notation entry := (binding Σ (H * F * list D) (answer Y E)).

  Definition written (r : api_result Y E) :=
    match r with Returned y => Stored y | Raised _ => Refused end.

  Definition get_spec : iProp Σ :=
    (□ ∀ d h a x w, slot a d Unchanged -∗ receiver h x -∗ runtime w None -∗
      run get (d,h) (λ out, ∃ after, ⌜step a x w out after⌝ ∗
        receiver h x ∗ runtime after (pending out) ∗ slot a d (written out)))%I.

  Lemma visit_keep :
    get_spec -∗ visit_spec model runtime receiver slot keep_binding no_cleanup.
  Proof.
    iIntros "#Hget !>" (d h a x w) "Hd Hh Hw".
    iApply (run_wand with "(Hget Hd Hh Hw)"). iIntros (r) "H".
    iDestruct "H" as (after Hstep) "(Hh & Hw & Hd)". iExists after.
    iSplit; first by iPureIntro; exists r.
    destruct r; rewrite /written /receipt /=; by iFrame.
  Qed.

  Theorem implement_simple count start :
    start_spec model runtime receiver name count start -∗ get_spec -∗
    tuple_spec model runtime receiver slot name count (tuple_binding keep_binding no_cleanup start).
  Proof.
    iIntros "Hs Hget". iApply (implement_tuple with "Hs"). by iApply visit_keep.
  Qed.

  Definition unit_post h f d t a x bytes w (r : answer Y E) :=
    (receiver h t ∗ name f bytes ∗ ∃ out after,
      ⌜r = single_result out ∧ step a x w out after⌝ ∗
      slot a d (written out) ∗ runtime after (pending out))%I.

  Lemma run_one (api : entry) h f d t a x bytes w :
    contents (arrays args) TuplePayload w t = Some [x] ->
    matches_body (spell a) bytes ->
    tuple_spec model runtime receiver slot name 1 api -∗
    receiver h t -∗ name f bytes -∗ slot a d Unchanged -∗ runtime w None -∗
    run api (h,f,[d]) (unit_post h f d t a x bytes w).
  Proof.
    iIntros (Ht Hfmt) "#Hapi Hh Hf Hd Hw".
    iPoseProof ("Hapi" $! h f [d] t [a] 1 bytes w with "[] Hh Hf [Hd] Hw") as "H".
    { iPureIntro. rewrite /profile /valid /body /= !app_nil_r.
      repeat split; try done. change (1 <= 8)%nat. lia. }
    { rewrite /fresh /=. by iFrame. }
    iApply (run_wand with "H"). iIntros (r) "($ & $ & H)".
    iDestruct "H" as (after Hparse) "[Hd Hw]".
    apply (one args spell step a t x w r after Ht) in Hparse as (out & Hstep & ->).
    iExists out, after. iSplit; first done.
    destruct out; rewrite /=; iDestruct "Hd" as "[Hd _]"; by iFrame.
  Qed.
End Simple.
