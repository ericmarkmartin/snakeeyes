From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Indexed ParseArgs ParseUnits.
From SnakeEyes.Iris Require Import Contract.

(* The parser supplies one argument loan and one destination to a unit.
   The two bindings can use the same function with different arguments.
   The dispose binding hides its result, which the parser ignores. *)
Section Algorithm.
  Context {Σ : gFunctors} {H D Y E : Type}.
  Variable visit : binding Σ (D * H) (unit_result Y E).
  Variable undo : binding Σ D unit.

  Fixpoint walk (ds : list D) (hs : list H)
      (K : list (progress Y) -> api_result unit E -> iProp Σ) : iProp Σ :=
    match ds, hs with
    | _, [] => K (repeat Skipped (length ds)) (Returned tt)
    | [], _::_ => False%I
    | d::rest, h::tail =>
        run visit (d,h) (λ out,
          match out with
          | Returned (y,b) => walk rest tail (λ steps r, K (Wrote y b :: steps) r)
          | Raised (written,e) => K (FailedAt written :: repeat Skipped (length rest)) (Raised e)
          end)
    end.

  Fixpoint rollback (ds : list D) (steps : list (progress Y)) (Q : iProp Σ) : iProp Σ :=
    match ds, steps with
    | [], [] => Q
    | d::rest, Wrote _ true :: tail => run undo d (λ _, rollback rest tail Q)
    | _::rest, _::tail => rollback rest tail Q
    | _, _ => False%I
    end.

  Lemma walk_wand ds hs K L :
    walk ds hs K -∗ (∀ steps r, K steps r -∗ L steps r) -∗ walk ds hs L.
  Proof.
    revert hs K L. induction ds as [|d ds IH]; intros [|h hs] K L; simpl;
      iIntros "H Hk"; try by iApply "Hk"; iExact "H".
    - done.
    - iApply (run_wand with "H"). iIntros ([[y b]|[written e]]) "H"; last by iApply "Hk".
      iApply (IH with "H"). iIntros (steps r) "H". by iApply "Hk".
  Qed.

  Lemma rollback_wand ds steps Q R :
    rollback ds steps Q -∗ (Q -∗ R) -∗ rollback ds steps R.
  Proof.
    revert steps. induction ds as [|d ds IH]; intros [|step steps]; simpl;
      iIntros "H Hk"; try done.
    - by iApply "Hk".
    - destruct step as [|written|y []]; try by iApply (IH with "H Hk").
      iApply (run_wand with "H"). iIntros (_) "H". by iApply (IH with "H Hk").
  Qed.

  Definition convert_binding : binding Σ (list D * list H) (answer Y E).
  Proof.
    refine (Binding _ _ _ (λ a Φ, walk a.1 a.2 (λ steps out,
      match out with
      | Returned _ => Φ (finished steps out)
      | Raised _ => rollback a.1 steps (Φ (finished steps out))
      end)) _).
    iIntros ([ds hs] Φ Ψ) "H Hk". iApply (walk_wand with "H").
    iIntros (steps [u|e]) "H"; first by iApply "Hk".
    iApply (rollback_wand with "H"). iApply "Hk".
  Defined.

  Context {F : Type}.
  Variable start : binding Σ (H * F * list D) (api_result (list H) E).

  Definition tuple_binding : binding Σ (H * F * list D) (answer Y E).
  Proof.
    refine (Binding _ _ _ (λ a Φ, run start a (λ input,
      match input with
      | Raised e => Φ (before_first (length a.2) e)
      | Returned hs => run convert_binding (a.2,hs) Φ
      end)) _).
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros ([hs|e]) "H"; last by iApply "Hk".
    by iApply (run_wand with "H Hk").
  Defined.
End Algorithm.

Section Rules.
  Context {Σ : gFunctors} {W O A Y E H D : Type}.
  Variable m : unit_model W O A Y E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable slot : A -> D -> cell_state Y -> iProp Σ.
  Variable visit : binding Σ (D * H) (unit_result Y E).
  Variable undo : binding Σ D unit.

  Fixpoint slots us ds states : iProp Σ :=
    match us, ds, states with
    | [], [], [] => emp%I
    | a::us, d::ds, s::rest => (slot a d s ∗ slots us ds rest)%I
    | _, _, _ => False%I
    end.
  Definition fresh us ds := slots us ds (repeat Unchanged (length us)).
  Definition loans hs xs := ([∗ list] h; x ∈ hs; xs, receiver h x)%I.

  Definition receipt a d step : iProp Σ :=
    (slot a d (initial step) ∗
      match step with
      | Wrote y true =>
          ∀ e w, slot a d (Stored y) -∗ runtime w (Some e) -∗
          run undo d (λ _, ∃ after, ⌜dispose m a y e w after⌝ ∗
            slot a d (Disposed y) ∗ runtime after (Some e))
      | _ => emp
      end)%I.

  Fixpoint receipts us ds steps : iProp Σ :=
    match us, ds, steps with
    | [], [], [] => emp%I
    | a::us, d::ds, step::rest => (receipt a d step ∗ receipts us ds rest)%I
    | _, _, _ => False%I
    end.

  (* Only a conversion that registered cleanup must justify an undo
     operation. The destination itself remains linear until the parser
     commits all writes or consumes the request on the failure path. *)
  Definition visit_post d h a x w out :=
    (∃ after, ⌜advance m a x w out after⌝ ∗
      receiver h x ∗ runtime after (unit_error out) ∗
      match out with
      | Returned (y,b) => receipt a d (Wrote y b)
      | Raised (written,_) => slot a d (initial (FailedAt written))
      end)%I.

  Definition visit_spec : iProp Σ :=
    (□ ∀ d h a x w, slot a d Unchanged -∗ receiver h x -∗ runtime w None -∗
      run visit (d,h) (visit_post d h a x w))%I.

  Definition visit_spec_for (permit : A -> O -> W -> Prop) : iProp Σ :=
    (□ ∀ d h a x w, ⌜permit a x w⌝ -∗
      slot a d Unchanged -∗ receiver h x -∗ runtime w None -∗
      run visit (d,h) (visit_post d h a x w))%I.

  Lemma restrict_visit permit : visit_spec -∗ visit_spec_for permit.
  Proof.
    iIntros "#H !>" (d h a x w _) "Hd Hh Hw". by iApply ("H" with "Hd Hh Hw").
  Qed.

  Lemma skipped us ds :
    fresh us ds -∗ receipts us ds (repeat Skipped (length us)).
  Proof.
    revert ds. induction us as [|a us IH]; intros [|d ds]; rewrite /fresh /=; iIntros "H"; try done.
    iDestruct "H" as "[Ha Hds]". rewrite /receipt /=. iSplitL "Ha"; first by iFrame.
    by iApply IH.
  Qed.

  Lemma run_walk_for permit us ds hs xs w :
    length ds = length us -> length xs <= length us -> safe_scan m permit us xs w ->
    visit_spec_for permit -∗ loans hs xs -∗ fresh us ds -∗ runtime w None -∗
    walk visit ds hs (λ steps out, ∃ after,
      ⌜scan m us xs w steps out after⌝ ∗ loans hs xs ∗
      receipts us ds steps ∗ runtime after (pending out)).
  Proof.
    revert ds hs xs w. induction us as [|a us IH]; intros ds hs xs w Hds Hxs Hsafe;
      iIntros "#Hvisit Hloan Hd Hw"; iDestruct (big_sepL2_length with "Hloan") as %Hhs.
    - destruct ds, hs, xs; simpl in *; try lia.
      iExists w. iFrame. by iPureIntro; constructor.
    - destruct ds as [|d ds]; first done. injection Hds as Hds.
      destruct xs as [|x xs], hs as [|h hs]; try done.
      + cbn [walk]. rewrite /= Hds. iExists w. iFrame "Hloan Hw".
        iSplit; first by iPureIntro; constructor.
        by iApply (skipped (a::us) (d::ds) with "Hd").
      + destruct Hsafe as [Hhere Hlater].
        iDestruct "Hloan" as "[Hh Hloan]". iDestruct "Hd" as "[Hd Hds]".
        iApply (run_wand with "(Hvisit [//] Hd Hh Hw)").
        iIntros ([[y b]|[written e]]) "H"; iDestruct "H" as (mid Ha) "(Hh & Hw & Hd)".
        * have Hle : length xs <= length us by simpl in Hxs; lia.
          iPoseProof (IH ds hs xs mid Hds Hle (Hlater y b mid Ha) with "Hvisit Hloan Hds Hw") as "Hrest".
          iApply (walk_wand with "Hrest").
          iIntros (steps out) "H". iDestruct "H" as (after Hscan) "(Hloan & Hds & Hw)".
          iExists after. rewrite /loans /=. iFrame. iPureIntro. by econstructor; eauto.
        * rewrite /= Hds. iExists mid. iSplit; first by iPureIntro; constructor.
          iPoseProof (skipped us ds with "Hds") as "Hds". rewrite /loans /= /receipt /=. by iFrame.
  Qed.

  Lemma run_walk us ds hs xs w :
    length ds = length us -> length xs <= length us ->
    visit_spec -∗ loans hs xs -∗ fresh us ds -∗ runtime w None -∗
    walk visit ds hs (λ steps out, ∃ after,
      ⌜scan m us xs w steps out after⌝ ∗ loans hs xs ∗
      receipts us ds steps ∗ runtime after (pending out)).
  Proof.
    iIntros (Hds Hxs) "Hv". iApply (run_walk_for _ us ds hs xs w Hds Hxs
      (unrestricted_scan m us xs w) with "[Hv]"). by iApply restrict_visit.
  Qed.

  Lemma commit us ds steps :
    receipts us ds steps -∗ slots us ds (finish (@Returned unit E tt) <$> steps).
  Proof.
    revert ds steps. induction us as [|a us IH]; intros [|d ds] [|step rest];
      simpl; iIntros "H"; try done.
    iDestruct "H" as "[[H _] Hrest]". iSplitL "H"; first by destruct step.
    by iApply IH.
  Qed.

  Lemma run_rollback us ds steps e w :
    receipts us ds steps -∗ runtime w (Some e) -∗
    rollback undo ds steps (∃ after, ⌜reclaim m us steps e w after⌝ ∗
      slots us ds (finish (Raised e) <$> steps) ∗ runtime after (Some e)).
  Proof.
    revert ds steps w. induction us as [|a us IH]; intros [|d ds] [|step rest] w;
      simpl; iIntros "H Hw"; try done.
    - iExists w. by iFrame.
    - iDestruct "H" as "[[Hd Hundo] Hrest]".
      destruct step as [|written|y []].
      all: try (iPoseProof (IH ds rest w with "Hrest Hw") as "Hreclaim";
        iApply (rollback_wand with "Hreclaim");
        iIntros "H"; iDestruct "H" as (after Hrec) "[Hrest Hw]";
        iExists after; simpl; by iFrame).
      iApply (run_wand with "(Hundo Hd Hw)"). iIntros (_) "H".
      iDestruct "H" as (mid Hu) "[Hd Hw]".
      iPoseProof (IH ds rest mid with "Hrest Hw") as "H".
      iApply (rollback_wand with "H"). iIntros "H".
      iDestruct "H" as (after Hrec) "[Hrest Hw]".
      iExists after. simpl. iFrame. iPureIntro. by exists mid.
  Qed.

  Definition result_post (action : W -> answer Y E -> W -> Prop) us ds w r :=
    (∃ after, ⌜action w r after⌝ ∗ slots us ds (outputs r) ∗
      runtime after (pending (outcome r)))%I.

  Lemma run_conversions_for permit us ds hs xs w :
    length ds = length us -> length xs <= length us -> safe_scan m permit us xs w ->
    visit_spec_for permit -∗ loans hs xs -∗ fresh us ds -∗ runtime w None -∗
    run (convert_binding visit undo) (ds,hs) (λ r,
      loans hs xs ∗ result_post (convert_all m us xs) us ds w r).
  Proof.
    iIntros (Hds Hxs Hsafe) "#Hvisit Hloan Hd Hw".
    iPoseProof (run_walk_for permit us ds hs xs w Hds Hxs Hsafe with "Hvisit Hloan Hd Hw") as "H".
    iApply (walk_wand with "H").
    iIntros (steps [[]|e]) "H"; iDestruct "H" as (mid Hscan) "(Hloan & Hsteps & Hw)".
    - iFrame "Hloan". iExists mid. iSplit.
      { iPureIntro. exists steps, (Returned tt), mid. done. }
      iFrame "Hw". by iApply commit.
    - iPoseProof (run_rollback us ds steps e mid with "Hsteps Hw") as "H".
      iApply (rollback_wand with "H").
      iIntros "H". iDestruct "H" as (after Hrec) "[Hslots Hw]".
      iFrame "Hloan". iExists after. iFrame. iPureIntro.
      by exists steps, (Raised e), mid.
  Qed.

  Lemma run_conversions us ds hs xs w :
    length ds = length us -> length xs <= length us ->
    visit_spec -∗ loans hs xs -∗ fresh us ds -∗ runtime w None -∗
    run (convert_binding visit undo) (ds,hs) (λ r,
      loans hs xs ∗ result_post (convert_all m us xs) us ds w r).
  Proof.
    iIntros (Hds Hxs) "Hv". iApply (run_conversions_for _ us ds hs xs w Hds Hxs
      (unrestricted_scan m us xs w) with "[Hv]"). by iApply restrict_visit.
  Qed.

  Context {F : Type}.
  Variable name : F -> text -> iProp Σ.
  Local Notation arguments_type := (H * F * list D)%type.

  Definition profile count n us (ds : list D) bytes :=
    valid m n us bytes ∧ length us = count ∧ length ds = count.

  (* A profile may also require facts about the supplied objects, such
     as readable termination for an uncounted byte string. *)
  Definition domain := (W -> O -> nat -> list A -> list D -> text -> Prop)%type.
  Definition positional_spec_for {X : Type} (input : H -> X -> iProp Σ)
      (action : nat -> list A -> X -> W -> answer Y E -> W -> Prop)
      (admit : W -> X -> nat -> list A -> list D -> text -> Prop)
      (entry : binding Σ arguments_type (answer Y E)) : iProp Σ :=
    (□ ∀ h f ds t us n bytes w, ⌜admit w t n us ds bytes⌝ -∗
      input h t -∗ name f bytes -∗ fresh us ds -∗ runtime w None -∗
      run entry (h,f,ds) (λ r, input h t ∗ name f bytes ∗
        result_post (action n us t) us ds w r))%I.

  Definition tuple_spec_for (admit : domain) :=
    positional_spec_for receiver (parse m) admit.

  Definition tuple_spec count := tuple_spec_for (λ _ _, profile count).

  Lemma restrict_tuple count (admit : domain) entry :
    (forall w t n us ds bytes, admit w t n us ds bytes -> profile count n us ds bytes) ->
    tuple_spec count entry -∗ tuple_spec_for admit entry.
  Proof.
    iIntros (Hok) "#H !>". iIntros (h f ds t us n bytes w Ha) "Hh Hf Hd Hw".
    iApply ("H" with "[] Hh Hf Hd Hw"). iPureIntro. by eapply Hok.
  Qed.

  Lemma run_one_for {X : Type} (input : H -> X -> iProp Σ)
      (action : nat -> list A -> X -> W -> answer Y E -> W -> Prop)
      (admit : W -> X -> nat -> list A -> list D -> text -> Prop)
      entry h f d t a x bytes w :
    (forall r after, action 1 [a] t w r after ->
      exists out, advance m a x w out after /\ r = single out) ->
    admit w t 1 [a] [d] bytes ->
    positional_spec_for input action admit entry -∗
    input h t -∗ name f bytes -∗ slot a d Unchanged -∗ runtime w None -∗
    run entry (h,f,[d]) (λ r, input h t ∗ name f bytes ∗ ∃ out after,
      ⌜r = single out ∧ advance m a x w out after⌝ ∗
      slot a d (initial (step_of out)) ∗ runtime after (unit_error out)).
  Proof.
    iIntros (Ht Hfmt) "#Hapi Hh Hf Hd Hw".
    iPoseProof ("Hapi" $! h f [d] t [a] 1 bytes w with "[//] Hh Hf [Hd] Hw") as "H".
    { rewrite /fresh /=. by iFrame. }
    iApply (run_wand with "H"). iIntros (r) "($ & $ & H)".
    iDestruct "H" as (after Hparse) "[Hd Hw]".
    apply Ht in Hparse as (out & Ha & ->).
    iExists out, after. iSplit; first done. iDestruct "Hd" as "[Hd _]".
    rewrite /single /= pending_status. by iFrame.
  Qed.

  Lemma run_single_for (admit : domain) entry h f d t a x bytes w :
    contents (arrays (arguments m)) TuplePayload w t = Some [x] ->
    admit w t 1 [a] [d] bytes ->
    tuple_spec_for admit entry -∗
    receiver h t -∗ name f bytes -∗ slot a d Unchanged -∗ runtime w None -∗
    run entry (h,f,[d]) (λ r, receiver h t ∗ name f bytes ∗ ∃ out after,
      ⌜r = single out ∧ advance m a x w out after⌝ ∗
      slot a d (initial (step_of out)) ∗ runtime after (unit_error out)).
  Proof.
    intros Ht. apply (run_one_for receiver (parse m) admit entry h f d t a x bytes w).
    intros r after. by apply parse_one.
  Qed.

  Lemma run_single entry h f d t a x bytes w :
    contents (arrays (arguments m)) TuplePayload w t = Some [x] ->
    matches_body (spelling m a) bytes ->
    tuple_spec 1 entry -∗
    receiver h t -∗ name f bytes -∗ slot a d Unchanged -∗ runtime w None -∗
    run entry (h,f,[d]) (λ r, receiver h t ∗ name f bytes ∗ ∃ out after,
      ⌜r = single out ∧ advance m a x w out after⌝ ∗
      slot a d (initial (step_of out)) ∗ runtime after (unit_error out)).
  Proof.
    intros Ht Hfmt. apply (run_single_for (λ _ _, profile 1) entry h f d t a x bytes w Ht).
    rewrite /profile /valid /body /= !app_nil_r.
    repeat split; try done. change (1 <= 8)%nat. lia.
  Qed.

  (* Preflight validates the tuple and count before visiting any unit.
     The binding lends each element and receives the loans back after
     cleanup, including when multiple positions alias the same object. *)
  Definition start_spec count (start : binding Σ arguments_type (api_result (list H) E)) :=
    (□ ∀ h f ds t us n bytes w, ⌜profile count n us ds bytes⌝ -∗
      receiver h t -∗ name f bytes -∗ runtime w None -∗
      run start (h,f,ds) (λ args, name f bytes ∗
        match args with
        | Returned hs => ∃ xs, ⌜preflight m n count t w (Returned xs) w⌝ ∗
            loans hs xs ∗ (loans hs xs -∗ receiver h t) ∗ runtime w None
        | Raised e => ∃ after, ⌜preflight m n count t w (Raised e) after⌝ ∗
            receiver h t ∗ runtime after (Some e)
        end))%I.

  Definition safe_profile permit count w t n us ds bytes :=
    profile count n us ds bytes /\ safe_parse m permit t n us w.

  Theorem implement_tuple_for permit count start :
    start_spec count start -∗ visit_spec_for permit -∗
    tuple_spec_for (safe_profile permit count) (tuple_binding visit undo start).
  Proof.
    iIntros "#Hstart #Hvisit !>" (h f ds t us n bytes w [Hok Hsafe]) "Hh Hf Hd Hw".
    iPoseProof ("Hstart" $! h f ds t us n bytes w with "[//] Hh Hf Hw") as "H".
    destruct Hok as (_ & <- & Hlen).
    iApply (run_wand with "H"). iIntros ([hs|e]) "[Hf H]".
    - iDestruct "H" as (xs Hpre) "(Hloan & Hclose & Hw)".
      have Hn : length xs <= length us.
      { pose proof (proj1 (preflight_unpack m n _ _ _ _ _) Hpre) as Hu.
        destruct (unpack_success _ _ _ _ _ _ _ Hu eq_refl) as (ys & _ & [_ Hle] & Heq & _).
        injection Heq as Heq. apply (inj (fmap (@Some O))) in Heq. by subst. }
      iPoseProof (run_conversions_for permit us ds hs xs w Hlen Hn (Hsafe xs w Hpre)
        with "Hvisit Hloan Hd Hw") as "H".
      iApply (run_wand with "H").
      iIntros (r) "[Hloan H]". iDestruct "H" as (after Hconv) "[Hd Hw]".
      iFrame "Hf". iSplitL "Hloan Hclose"; first by iApply "Hclose".
      iExists after. iFrame. iPureIntro. by exists (Returned xs), w.
    - iDestruct "H" as (after Hpre) "[Hh Hw]". simpl. rewrite Hlen.
      iFrame "Hh Hf". iExists after. iFrame. iPureIntro. by exists (Raised e), after.
  Qed.

  Theorem implement_tuple count start :
    start_spec count start -∗ visit_spec -∗ tuple_spec count (tuple_binding visit undo start).
  Proof.
    iIntros "Hs Hv".
    iPoseProof (implement_tuple_for (λ _ _ _, True) count start
      with "Hs [Hv]") as "#H"; first by iApply restrict_visit.
    iIntros "!>" (h f ds t us n bytes w Hok) "Hh Hf Hd Hw".
    iApply ("H" with "[] Hh Hf Hd Hw"). iPureIntro.
    split; first done. intros xs ready _. apply unrestricted_scan.
  Qed.
End Rules.
