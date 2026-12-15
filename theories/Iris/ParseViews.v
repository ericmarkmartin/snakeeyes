From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text StringBuffers
  BufferExports BufferAccess ParseUnits ParseStrings ParseViews.
From SnakeEyes.Iris Require Import Contract BufferAccess ParseUnits.
Local Open Scope Z_scope.

Section Slots.
  Context {Σ : gFunctors} {T O B P : Type}.
  Variable space cleared empty : P -> iProp Σ.
  Variable encoded : P -> O -> B -> text -> iProp Σ.
  Variable fields : P -> issued T O B -> iProp Σ.
  Variable ticket : T -> export_view O B -> iProp Σ.

  Definition held p (v : view T O B) :=
    match v with
    | NullView => empty p
    | TextView x b bs => encoded p x b bs
    | Exported i => active fields ticket p i
    end.

  Definition view_slot a (d : format * P) (state : cell_state (view T O B)) :=
    (⌜a = d.1⌝ ∗ match state with
      | Unchanged | Refused => space d.2
      | Stored v => held d.2 v
      | Disposed _ => cleared d.2
      end)%I.
End Slots.

Section Views.
  Context {Σ : gFunctors} {W O B K T E H P N : Type}.
  Variable m : view_model W O B K T E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable integer : N -> Z -> Prop.
  Variable space cleared empty : P -> iProp Σ.
  Variable encoded : P -> O -> B -> text -> iProp Σ.
  Variable fields : P -> issued T O B -> iProp Σ.
  Variable ticket : T -> export_view O B -> iProp Σ.
  Local Notation access := (exports (sources m)).
  Local Notation output := (view T O B).
  Local Notation slot := (view_slot space cleared empty encoded fields ticket).
  Local Notation live := (held empty encoded fields ticket).

  Variable get : binding Σ (H * P * N) (api_result (issued T O B) E).
  Variable clear : binding Σ unit unit.
  Variable complain : binding Σ H E.
  Variable code : bool -> N.

  Definition clear_spec :=
    (□ ∀ e w, runtime w (Some e) -∗ run clear tt (λ _,
      ∃ after, ⌜clear_error m e w after⌝ ∗ runtime after None))%I.
  Definition complain_spec :=
    (□ ∀ h x w, receiver h x -∗ runtime w None -∗ run complain h (λ e,
      ∃ after, ⌜need_writable m x w e after⌝ ∗ receiver h x ∗ runtime after (Some e)))%I.

  Definition creation_spec (action : O -> effect W output E)
      (entry : binding Σ (P * H) (api_result output E)) :=
    (□ ∀ p h x w, space p -∗ receiver h x -∗ runtime w None -∗ run entry (p,h)
      (λ r, ∃ after, ⌜action x w r after⌝ ∗ receiver h x ∗ runtime after (pending r) ∗
         match r with Returned v => live p v | Raised _ => space p end))%I.

  Definition request_entry (write : bool) : binding Σ (P * H) (api_result output E).
  Proof.
    refine {| run := λ a Φ, run get (a.2,a.1,code write) (λ r,
      match r with
      | Returned i => Φ (Returned (Exported i))
      | Raised e => if write then run clear tt (λ _, run complain a.2 (λ e', Φ (Raised e')))
                    else Φ (Raised e)
      end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros ([i|e]) "H"; first by iApply "Hk".
    destruct write; last by iApply "Hk".
    iApply (run_wand with "H"). iIntros (_) "H".
    iApply (run_wand with "H"). iIntros (e') "H". by iApply "Hk".
  Defined.

  Theorem implement_request write :
    integer (code write) (flags write) ->
    acquire_spec access runtime receiver integer space fields ticket get -∗
    clear_spec -∗ complain_spec -∗
    creation_spec (request m write) (request_entry write).
  Proof.
    iIntros (Hcode). iIntros "#Hget #Hclear #Hreport !>" (p h x w) "Hp Hh Hw".
    iPoseProof ("Hget" $! h p (code write) x (flags write) w with "[//] Hh Hp Hw") as "H".
    iApply (run_wand with "H"). iIntros ([i|e]) "[Hh H]".
    - iDestruct "H" as (after Hget) "[Hw Hp]". iExists after. by iFrame.
    - iDestruct "H" as (failed Hget) "[Hw Hp]". destruct write; last first.
      { iExists failed. by iFrame. }
      iApply (run_wand with "(Hclear Hw)"). iIntros (_) "H".
      iDestruct "H" as (ready Hclear) "Hw".
      iApply (run_wand with "(Hreport Hh Hw)"). iIntros (e') "H".
      iDestruct "H" as (after Hreport) "[Hh Hw]". iExists after. iFrame.
      iPureIntro. by exists e,failed,ready.
  Qed.

  Variable utf8 : binding Σ H (api_result (B * text) E).
  Variable fill : binding Σ (P * H * B * text) unit.
  Definition fill_text_spec :=
    (□ ∀ p h b bytes x initial w,
        ⌜utf8_view (views (sources m)) x initial (Returned (b,bytes)) w⌝ -∗
        receiver h x -∗ space p -∗ runtime w None -∗
        run fill (p,h,b,bytes) (λ _, receiver h x ∗ encoded p x b bytes ∗ runtime w None))%I.

  Definition text_entry : binding Σ (P * H) (api_result output E).
  Proof.
    refine {| run := λ a Φ, run utf8 a.2 (λ r,
      match r with
      | Returned (b,bytes) => run fill (a.1,a.2,b,bytes)
          (λ _, (∃ x, Φ (Returned (TextView x b bytes)))%I)
      | Raised e => Φ (Raised e)
      end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros ([[b bytes]|e]) "H"; last by iApply "Hk".
    iApply (run_wand with "H"). iIntros (_) "H".
    iDestruct "H" as (x) "H". iExists x. by iApply "Hk".
  Defined.

  Theorem implement_text :
    unary_spec runtime receiver (utf8_view (views (sources m))) utf8 -∗
    fill_text_spec -∗ creation_spec (obtain m FillUTF8) text_entry.
  Proof.
    iIntros "#Hutf #Hfill !>" (p h x w) "Hp Hh Hw".
    iApply (run_unary with "Hutf Hh Hw").
    iIntros ([[b bytes]|e] after Hutf) "Hh Hw".
    - iPoseProof ("Hfill" $! p h b bytes x w after with "[//] Hh Hp Hw") as "H".
      iApply (run_wand with "H"). iIntros (_) "(Hh & Hp & Hw)".
      iExists x,after. iFrame.
      iPureIntro. by exists (Returned (b,bytes)),after.
    - iExists after. iFrame. iPureIntro. by exists (Raised e),after.
  Qed.

  Variable fill_null : binding Σ P unit.
  Definition fill_null_spec :=
    (□ ∀ p w, space p -∗ runtime w None -∗ run fill_null p (λ _, empty p ∗ runtime w None))%I.

  Definition null_entry : binding Σ (P * H) (api_result output E).
  Proof.
    refine {| run := λ a Φ, run fill_null a.1 (λ _, Φ (Returned NullView)) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (_) "H". by iApply "Hk".
  Defined.

  Lemma implement_null :
    fill_null_spec -∗ creation_spec (obtain m FillNull) null_entry.
  Proof.
    iIntros "#Hfill !>" (p h x w) "Hp Hh Hw".
    iApply (run_wand with "(Hfill Hp Hw)"). iIntros (_) "[Hp Hw]".
    iExists w. by iFrame.
  Qed.

  Definition select_entry path :=
    match path with
    | FillNull => null_entry
    | FillUTF8 => text_entry
    | Request write => request_entry write
    end.

  Lemma implement_creation :
    (forall write, integer (code write) (flags write)) ->
    acquire_spec access runtime receiver integer space fields ticket get -∗
    clear_spec -∗ complain_spec -∗
    unary_spec runtime receiver (utf8_view (views (sources m))) utf8 -∗
    fill_text_spec -∗ fill_null_spec -∗
    (∀ action, creation_spec (obtain m action) (select_entry action)).
  Proof.
    iIntros (Hcode) "#Hget #Hclear #Hreport #Hutf #Hfill #Hnull".
    iIntros ([| |write]).
    - by iApply implement_null.
    - by iApply (implement_text with "Hutf Hfill").
    - by iApply (implement_request write (Hcode write) with "Hget Hclear Hreport").
  Qed.

  Variable drop : binding Σ P unit.
  Definition drop_spec :=
    (□ ∀ p v w err, live p v -∗ runtime w err -∗ run drop p (λ _,
       cleared p ∗ ∃ after, ⌜release_view m v err w after⌝ ∗ runtime after err))%I.

  Lemma implement_drop :
    release_spec access runtime cleared fields ticket drop -∗
    (□ ∀ p w err, empty p -∗ runtime w err -∗ run drop p (λ _, cleared p ∗ runtime w err)) -∗
    (□ ∀ p x b bytes w err, encoded p x b bytes -∗ runtime w err -∗ run drop p (λ _,
       cleared p ∗ ∃ after, ⌜release_view m (TextView x b bytes) err w after⌝ ∗
          runtime after err)) -∗ drop_spec.
  Proof.
    iIntros "#Hrelease #Hnull #Htext !>" (p [|x b bytes|i] w err) "Hp Hw".
    - iApply (run_wand with "(Hnull Hp Hw)"). iIntros (_) "[$ Hw]". iExists w. by iFrame.
    - iApply ("Htext" with "Hp Hw").
    - iApply ("Hrelease" with "Hp Hw").
  Qed.

  Variable choose : binding Σ (format * H) path.
  Definition route_spec :=
    (□ ∀ a h x w, receiver h x -∗ runtime w None -∗ run choose (a,h) (λ action,
        ⌜action = route m a x w⌝ ∗ receiver h x ∗ runtime w None))%I.

  Definition visit_entry : binding Σ (format * P * H) (unit_result output E).
  Proof.
    refine {| run := λ a Φ, run choose (a.1.1,a.2) (λ action,
      run (select_entry action) (a.1.2,a.2) (λ r, Φ (register r))) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (action) "H".
    iApply (run_wand with "H"). iIntros (r) "H". by iApply "Hk".
  Defined.

  Definition undo_entry : binding Σ (format * P) unit.
  Proof.
    refine {| run := λ d Φ, run drop d.2 Φ |}.
    iIntros (d Φ Ψ) "H Hk". by iApply (run_wand with "H Hk").
  Defined.

  (* This is the receipt that the common parser either returns as an
     active descriptor or spends while propagating a later exception. *)
  Theorem implement_visit :
    route_spec -∗
    (∀ action, creation_spec (obtain m action) (select_entry action)) -∗
    drop_spec -∗ visit_spec (buffers m) runtime receiver slot visit_entry undo_entry.
  Proof.
    iIntros "#Hroute #Hentries #Hdrop !>" ([a p] h a' x w) "[%Ha Hp] Hh Hw". simpl in Ha. subst a'.
    iApply (run_wand with "(Hroute Hh Hw)"). iIntros (action) "(-> & Hh & Hw)".
    iPoseProof ("Hentries" $! (route m a x w) p h x w with "Hp Hh Hw") as "H".
    iApply (run_wand with "H"). iIntros ([v|e]) "H".
    - iDestruct "H" as (after Hget) "(Hh & Hw & Hp)". iExists after.
      iSplit; first by iPureIntro; exists (Returned v).
      iFrame "Hh Hw". iSplitL "Hp"; first by iFrame.
      iIntros (err ready) "[_ Hp] Hw".
      iApply (run_wand with "(Hdrop Hp Hw)"). iIntros (_) "[Hp H]".
      iDestruct "H" as (last Hdrop) "Hw". iExists last. by iFrame.
    - iDestruct "H" as (after Hget) "(Hh & Hw & Hp)". iExists after.
      iSplit; first by iPureIntro; exists (Raised e). by iFrame.
  Qed.
End Views.
