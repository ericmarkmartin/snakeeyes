From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects ParseUnits ParseKeywords KeywordCode
  KeywordScan KeywordEvaluate KeywordFinalizer KeywordFrames.
From SnakeEyes.Iris Require Import Contract Realization Ownership Tracing GraphBootstrap
  ParseUnits KeywordMachine KeywordEvaluate KeywordFrames.

(* Writable destinations are exclusive ghost cells. A stored buffer
   includes a distinct root for its provider, returned on disposal. *)
Section Interpreter.
  Context `{!objectsG Σ nat, !ghost_varG Σ (world * option nat * option nat),
    !ghost_varG Σ (field * cell_state value)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation free := (runtime γ η).
  Local Notation loan := (held γ η).

  Definition slot a d (st : cell_state value) :=
    (ghost_var d 1 (a,st) ∗
      match st with Stored Ticket => root γ exporter | _ => emp end)%I.

  Lemma lookup_update key w :
    let r := KeywordFinalizer.lookup key w in
    free w None ==∗ acquired free loan r.2 r.1.
  Proof.
    iIntros (r) "Hw". unfold r.
    iMod (log_event γ η (LookupKey key) w None None with "Hw") as "Hw".
    destruct (classify_lookup key w) as [-> | ->].
    - iMod (log_event γ η Compare _ None None with "Hw") as "Hw".
      iApply (signal with "Hw"); [apply comparison_live|done].
    - destruct (take_named key (rows w)).1 as [x|] eqn:Hx; last done.
      iApply (pin with "Hw"). exact (row_live _ _ _ Hx).
  Qed.

  Lemma visit_update a x d w :
    allowed a x w -> loan w None x -∗ slot a d Unchanged ==∗
    let r := KeywordFinalizer.convert a x w in
    loan r.2 (unit_error r.1) x ∗ slot a d (initial (step_of r.1)).
  Proof.
    iIntros (Hok) "Hx [Hd _]". destruct a.
    - iMod (issue γ η w x with "Hx") as "[Hx Hticket]".
      iMod (log_event γ η Acquire w None (Some x) with "Hx") as "Hx".
      iMod (ghost_var_update (Export,Stored Ticket) with "Hd") as "Hd".
      by iFrame.
    - iMod (ghost_var_update (Optional,Stored (Pointer x)) with "Hd") as "Hd".
      by iFrame.
    - destruct Hok as [-> Hstage].
      iMod (detach γ η w Hstage with "Hx") as "Hx".
      iMod (log_event γ η Truth _ None (Some predicate) with "Hx") as "Hx".
      iMod (ghost_var_update (Test,Stored Flag) with "Hd") as "Hd".
      iMod (log_event γ η StoreFlag _ None (Some predicate) with "Hx") as "Hx".
      by iFrame.
  Qed.

  Lemma dispose_update a y d e w :
    registered model allowed a y ->
    slot a d (Stored y) -∗ free w (Some e) ==∗
    slot a d (Disposed y) ∗ free (note Release w) (Some e).
  Proof.
    iIntros ((x & start & mid & _ & H)) "[Hd Hticket] Hw".
    destruct a; try discriminate. injection H as <- _.
    iMod (unpin γ η w (Some e) with "Hticket Hw") as "Hw".
    iMod (log_event γ η Release _ (Some e) None with "Hw") as "Hw".
    iMod (ghost_var_update (Export,Disposed Ticket) with "Hd") as "Hd".
    by iFrame.
  Qed.

  Theorem primitive_updates : updates model free loan slot positional allowed.
  Proof.
    split; [|split; [|split; [|split; [|split]]]].
    - intros x w ->. apply pin, exporter_live.
    - exact lookup_update.
    - exact visit_update.
    - intros x w err. apply discard.
    - iIntros (why w) "Hw".
      iMod (log_event γ η (Report (classify why w)) w None None with "Hw") as "Hw".
      iApply (signal with "Hw"); [apply type_error_live|done].
    - exact dispose_update.
  Qed.

  Definition parser := implementation model free loan slot positional allowed.

  Theorem result how p q r :
    fresh slot specification [p;q;r] -∗ free (start how) None -∗
    run (execute parser (task how)) [p;q;r] (λ actual,
      ⌜actual = response how⌝ ∗ slots slot specification [p;q;r] (outputs (response how)) ∗
      free (finished how) (pending (status how))).
  Proof.
    iIntros "Hd Hw".
    iPoseProof (execute_exact model free loan slot positional allowed (task how) specification
      [p;q;r] (start how) (inputs_valid how) eq_refl (enough_space how) (units_safe how)
      with "Hd Hw") as "H".
    iEval (rewrite executed) in "H". done.
  Qed.

  Theorem realize how p q r :
    slot Export p Unchanged -∗ slot Optional q Unchanged -∗ slot Test r Unchanged -∗
    free (start how) None ==∗
    slot Export p (match how with Add => Stored Ticket | _ => Disposed Ticket end) ∗
    slot Optional q Unchanged ∗ slot Test r (Stored Flag) ∗
    free (finished how) (pending (status how)).
  Proof.
    iIntros "Hp Hq Hr Hw".
    iPoseProof (result how p q r with "[Hp Hq Hr] Hw") as "H"; first by iFrame.
    iMod (realize_execute _ _ (engine_available _ _ _ _ _ _ primitive_updates)
      [p;q;r] _ with "H") as (actual) "(_ & ($ & $ & $ & _) & $)". done.
  Qed.
End Interpreter.

Section Scenarios.
  Context `{!objectsG Σ nat, !ghost_varG Σ (world * option nat * option nat),
    !ghost_varG Σ (field * cell_state value)}.

  Theorem retired_after_truth how :
    ⊢ |==> ∃ γ η p q r,
      runtime γ η (finished how) (pending (status how)) ∗
      ([∗ mset] x ∈ fixed, root γ x) ∗
      slot γ Export p (match how with Add => Stored Ticket | _ => Disposed Ticket end) ∗
      slot γ Optional q Unchanged ∗ slot γ Test r (Stored Flag) ∗
      retired γ predicate ∗ ⌜~live (heap (finished how)) predicate⌝.
  Proof.
    iMod (bootstrap_graph _ _ (closed (start how)) (rooted_at (start how)))
      as (γ) "(Hs & _ & Hroots)".
    iMod (ghost_var_alloc (start how,@None nat,@None nat))
      as (η) "Hv".
    iMod (ghost_var_alloc (Export,@Unchanged value)) as (p) "Hp".
    iMod (ghost_var_alloc (Optional,@Unchanged value)) as (q) "Hq".
    iMod (ghost_var_alloc (Test,@Unchanged value)) as (r) "Hr".
    iMod (realize γ η how p q r with "[Hp] [Hq] [Hr] [Hs Hv]") as "(Hp & Hq & Hr & Hw)";
      [by iFrame|by iFrame|by iFrame|iExists fixed; iFrame; iPureIntro; split; [exact absent|done]|].
    iAssert (retired γ predicate) as "#Hdead".
    { iDestruct "Hw" as (rs _) "(_ & _ & _ & _ & Hgone)". done. }
    iModIntro. iExists γ,η,p,q,r. iFrame "Hw Hroots Hp Hq Hr Hdead". iPureIntro.
    apply subject_dead.
  Qed.
End Scenarios.
