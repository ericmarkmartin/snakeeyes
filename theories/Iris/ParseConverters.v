From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text ParseArgs PathConversion ParseUnits ParseConverters.
From SnakeEyes.Iris Require Import Contract PathConversion ParseUnits.

(* D carries the function, destination and its previous contents.
   The converter argument is a borrowed object. Cleanup receives the
   same destination but a null input and a pending exception. *)
Section Paths.
  Context {Σ : gFunctors} {W O E H C L S : Type}.
  Variable args : parser W O E.
  Variable paths : path_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable absent : H.
  Variable saved : L -> S -> iProp Σ.
  Variable strong : L -> O -> iProp Σ.
  Variable cleared : L -> iProp Σ.
  Variable call : C -> binding Σ (H * L) response.
  Local Notation D := (C * L * S)%type.
  Local Notation units := (path_units args paths).

  Definition path_slot kind (d : D) state :=
    (converter_spec paths runtime receiver absent saved strong cleared kind (call d.1.1) ∗
      match state with
      | Unchanged | Refused => saved d.1.2 d.2
      | Stored obj => strong d.1.2 obj
      | Disposed _ => cleared d.1.2
      end)%I.

  Definition visit_path : binding Σ (D * H) (api_result (O * bool) E).
  Proof.
    refine {| run := λ a Φ, run (call a.1.1.1) (a.2,a.1.1.2) (λ code,
      ∃ out, ⌜code = reply out⌝ ∗ Φ (register out))%I |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros (code) "H". iDestruct "H" as (out Heq) "H".
    iExists out. iSplit; first done. by iApply "Hk".
  Defined.

  Definition undo_path : binding Σ D unit.
  Proof.
    refine {| run := λ d Φ, run (call d.1.1) (absent,d.1.2) (λ _, Φ tt) |}.
    iIntros (d Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros (_) "H". by iApply "Hk".
  Defined.

  Lemma path_visits :
    ⊢ visit_spec units runtime receiver path_slot visit_path undo_path.
  Proof.
    iIntros "!>" (d h k x w) "[#Hapi Hd] Hx Hw".
    iDestruct "Hapi" as "[#Hconvert #Hcleanup]".
    iApply (run_wand with "(Hconvert Hx Hd Hw)"). iIntros (code) "[Hx H]".
    iDestruct "H" as (out after [Hcode Hout]) "[Hd Hw]".
    iExists out. iSplit; first done. iExists after. iSplit; first by iPureIntro; exists out.
    iFrame "Hx". destruct out as [y|e]; simpl.
    - iFrame "Hw". iSplitL "Hd".
      + rewrite /path_slot /=. iFrame. by iSplit.
      + iIntros (e mid) "[_ Hd] Hw".
        iApply (run_wand with "(Hcleanup Hd Hw)"). iIntros (status) "(_ & Hd & H)".
        iDestruct "H" as (final Hdrop) "Hw".
        iExists final. iSplit; first done. rewrite /path_slot /=. iFrame. by iSplit.
    - rewrite /path_slot /=. iFrame. by iSplit.
  Qed.

  Context {F : Type}.
  Variable name : F -> text -> iProp Σ.
  Local Notation entry := (binding Σ (H * F * list D) (answer O E)).

  Definition paths_spec count (api : entry) :=
    tuple_spec units runtime receiver path_slot name count api.

  Theorem implement_paths count start :
    start_spec units runtime receiver name count start -∗
    paths_spec count (tuple_binding visit_path undo_path start).
  Proof.
    iIntros "H". iApply (implement_tuple with "H"). iApply path_visits.
  Qed.

  Lemma run_pair api h f d1 d2 t x y k l bytes w :
    Indexed.contents (arrays args) Indexed.TuplePayload w t = Some [x;y] ->
    matches_body [79%Z;38%Z;79%Z;38%Z] bytes ->
    paths_spec 2 api -∗ receiver h t -∗ name f bytes -∗
    path_slot k d1 Unchanged -∗ path_slot l d2 Unchanged -∗ runtime w None -∗
    run api (h,f,[d1;d2]) (λ r, receiver h t ∗ name f bytes ∗ ∃ after,
      ⌜pair_cases paths k l x y w r after⌝ ∗
      slots path_slot [k;l] [d1;d2] (outputs r) ∗ runtime after (Effects.pending (outcome r))).
  Proof.
    iIntros (Ht Hfmt) "#Hapi Hh Hf Hd1 Hd2 Hw".
    iPoseProof ("Hapi" $! h f [d1;d2] t [k;l] 2 bytes w
      with "[] Hh Hf [Hd1 Hd2] Hw") as "H".
    { iPureIntro. repeat split; try done. change (2 <= 8)%nat. lia. }
    { rewrite /fresh /=. by iFrame. }
    iApply (run_wand with "H"). iIntros (r) "($ & $ & H)".
    iDestruct "H" as (after Hparse) "H". iExists after. iFrame.
    iPureIntro. by apply (paths_pair args paths k l t x y w r after Ht).
  Qed.
End Paths.
