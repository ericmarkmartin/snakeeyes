From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Integral IntegerWidths IndexedInteger
  LongOrder MethodIndex Methods.
From SnakeEyes.Iris Require Import Contract Effects Argument Methods LengthConversion Publication
  MethodIndex Realization RealizeEffects Loan UnaryRefinement.
Require SnakeEyes.Iris.Integral.
Require SnakeEyes.Iris.HashInteger.

Section Bindings.
  Context {Σ : gFunctors} {O E : Type}.
  Local Notation number := (api_result Z E).
  Variable report : binding Σ Z number.
  Variable drop : binding Σ O unit.

  Definition checked : binding Σ Z number.
  Proof.
    refine {| run := λ n Φ, if fits true 64 n then Φ (Returned n) else run report n Φ |}.
    iIntros (n Φ Ψ) "H Hk". destruct (fits true 64 n).
    - by iApply "Hk".
    - by iApply (run_wand with "H Hk").
  Defined.

  (* The temporary's identity and its mathematical value have distinct
     uses. The range check only needs the latter. *)
  Definition finish_binding order : binding Σ (O * Z) number :=
    let release := reindex_binding drop fst in
    match order with
    | ReleaseFirst => chain_binding (cleanup_binding (pure_binding snd) release) checked
    | ReportFirst => cleanup_binding (reindex_binding checked snd) release
    end.

  Variable read : binding Σ O (option Z).
  Variable acquire : binding Σ O (api_result (O * Z) E).

  Definition signed_binding (order : conversion_order) : binding Σ O number.
  Proof.
    refine {| run := λ x Φ, run read x (λ payload, match payload with
      | Some n => run checked n Φ
      | None => run (chain_binding acquire (finish_binding order)) x Φ
      end) |}.
    iIntros (x Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros ([n|]) "H".
    - by iApply (run_wand checked with "H Hk").
    - by iApply (run_wand (chain_binding acquire (finish_binding order)) with "H Hk").
  Defined.

  Lemma realize_checked :
    realizable report -> realizable checked.
  Proof.
    iIntros (Hreport n Φ) "H". rewrite /checked /=.
    destruct (fits true 64 n); last by iApply Hreport. by iExists (Returned n).
  Qed.

  Lemma realize_finish order :
    realizable report -> realizable drop -> realizable (finish_binding order).
  Proof.
    intros Hr Hd. destruct order.
    - apply realize_chain; last by apply realize_checked.
      apply realize_cleanup; first apply realize_pure. by apply realize_reindex.
    - apply realize_cleanup; apply realize_reindex; last done. by apply realize_checked.
  Qed.

  Lemma realize_signed order :
    realizable report -> realizable drop -> realizable read -> realizable acquire ->
    realizable (signed_binding order).
  Proof.
    iIntros (Hr Hd Hv Ha x Φ) "H". iMod (Hv x _ with "H") as ([n|]) "H".
    - by iApply (realize_checked Hr).
    - by iApply (realize_chain _ _ Ha (realize_finish order Hr Hd)).
  Qed.
End Bindings.

Section Implementation.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable m : indexed_integer W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation number := (api_result Z E).
  Local Notation ints := (base m).
  Local Notation raise := (raise_integer ints OutsideRange).
  Local Notation convert := (in_range_or_raise m true 64).
  Local Notation handle := (logical_handle hold).
  Implicit Types (w : W) (x tmp : O) (n : Z).

  Definition payload_spec (read : binding Σ O (option Z)) : iProp Σ :=
    (□ ∀ x w, hold x -∗ runtime w None -∗ run read x (λ payload,
      ⌜payload = integer_payload ints w x⌝ ∗ hold x ∗ runtime w None))%I.

  Definition report_spec (report : binding Σ Z number) : iProp Σ :=
    (□ ∀ n w, ⌜fits true 64 n = false⌝ -∗ runtime w None -∗
      run_effect runtime report n (reject raise) w (λ _ _, emp))%I.

  Lemma run_checked report n w (P : iProp Σ) :
    report_spec report -∗ P -∗ runtime w None -∗
    run_effect runtime (checked report) n (convert n) w (λ _ _, P).
  Proof.
    iIntros "#Hreport HP Hw". rewrite /run_effect /checked /in_range_or_raise /=.
    destruct (fits true 64 n) eqn:Hn.
    - iExists w. iFrame. done.
    - iApply (run_wand with "(Hreport [//] Hw)"). iIntros (out) "H".
      iDestruct "H" as (after Herr) "[_ Hw]". iExists after. by iFrame.
  Qed.

  (* Both branches consume exactly the temporary reference. In the
     second branch the release sees the pending error of the conversion. *)
  Lemma run_finish order report drop tmp n w :
    report_spec report -∗ drop_value_spec runtime hold (release m) drop -∗
    hold tmp -∗ runtime w None -∗
    run_effect runtime (finish_binding report drop order) (tmp,n)
      (finish m order (tmp,n)) w (λ _ _, emp).
  Proof.
    iIntros "#Hreport #Hdrop Htmp Hw". destruct order.
    - iApply (run_wand drop with "(Hdrop Htmp Hw)"). iIntros (u) "H".
      iDestruct "H" as (mid Hd) "Hw".
      iPoseProof (run_checked report n mid emp%I with "Hreport [] Hw") as "H"; first done.
      iApply (run_wand (checked report) with "H").
      iIntros (out) "H". iDestruct "H" as (after Htest) "[_ Hw]".
      iExists after. iFrame "Hw". iPureIntro.
      exists (Returned n), mid. split; last done. by exists w.
    - iPoseProof (run_checked report n w (hold tmp) with "Hreport Htmp Hw") as "H".
      iApply (run_wand (checked report) with "H").
      iIntros (out) "H". iDestruct "H" as (mid Htest) "[Htmp Hw]".
      iApply (run_wand drop with "(Hdrop Htmp Hw)"). iIntros (u) "H".
      iDestruct "H" as (after Hd) "Hw". iExists after. iFrame "Hw".
      iPureIntro. by exists mid.
  Qed.

  Theorem implement_signed order report drop read acquire :
    report_spec report -∗ drop_value_spec runtime hold (release m) drop -∗
    payload_spec read -∗ acquire_index_spec runtime hold (index m) acquire -∗
    unary_spec runtime handle (signed m order) (signed_binding report drop read acquire order).
  Proof.
    iIntros "#Hreport #Hdrop #Hread #Hacquire !>" (p x w) "[-> Hx] Hw".
    iApply (run_wand read with "(Hread Hx Hw)"). iIntros (payload) "(-> & Hx & Hw)".
    rewrite /unary_post /signed. destruct (integer_payload ints w x) as [n|].
    - iApply (run_checked report n w (handle x x) with "Hreport [Hx] Hw"). by iFrame.
    - iApply (run_chain runtime acquire (finish_binding report drop order) x
        (index m x) (finish m order) w _ (λ _ _, handle x x) with "(Hacquire Hx Hw) []").
      + iIntros (e after _) "[Hx _]". by iFrame.
      + iIntros ([tmp n] mid _) "[Hx Htmp] Hw".
        iPoseProof (run_finish order report drop tmp n mid with "Hreport Hdrop Htmp Hw") as "H".
        iApply (run_effect_wand with "H").
        iIntros (out after _) "_". by iFrame.
  Qed.

  Theorem implement_borrowed {H} (receiver : H -> O -> iProp Σ)
      order resolve report drop read acquire :
    loan_spec runtime receiver hold resolve -∗ report_spec report -∗
    drop_value_spec runtime hold (release m) drop -∗ payload_spec read -∗
    acquire_index_spec runtime hold (index m) acquire -∗
    unary_spec runtime receiver (signed m order)
      (loan_binding resolve (signed_binding report drop read acquire order)).
  Proof.
    iIntros "Hresolve Hreport Hdrop Hread Hacquire".
    iApply (implement_loan with "Hresolve").
    by iApply (implement_signed with "Hreport Hdrop Hread Hacquire").
  Qed.
End Implementation.

Section Methods.
  Context {Σ : gFunctors} {W O E Slot : Type} `{Countable O}.
  Variable methods : method_model W O Slot E.
  Variable protocol : index_protocol W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation m := (through_methods methods protocol).
  Local Notation payload := HashInteger.payload_binding.

  (* The fast path observes integer subclasses without invoking their
     override. A subclass returned by __index__ goes through validation,
     including its warning and any exceptional cleanup. *)
  Lemma read_method_integer read :
    integer_view_spec runtime hold protocol read -∗
    payload_spec m runtime hold (payload read).
  Proof.
    iIntros "#Hread !>" (x w) "Hx Hw".
    iApply (run_wand read with "(Hread Hx Hw)"). iIntros (seen) "(%Hseen & $ & $)".
    iPureIntro. symmetry. destruct seen; [done|exact (proj1 Hseen)|exact (proj1 Hseen)].
  Qed.

  Theorem implement_method_signed order report release read retain call fail warn :
    report_spec m runtime report -∗
    drop_value_spec runtime hold (release_index protocol) release -∗
    integer_view_spec runtime hold protocol read -∗
    index_retain_spec protocol runtime hold retain -∗
    index_method_spec methods protocol runtime hold call -∗
    invalid_index_spec runtime hold protocol fail -∗
    index_warning_spec runtime hold protocol warn -∗
    unary_spec runtime (logical_handle hold) (signed m order)
      (signed_binding report release (payload read)
        (acquire_binding read retain call (validate_binding read fail warn release)) order).
  Proof.
    iIntros "Hreport #Hdrop #Hread Hretain Hcall Hfail Hwarn".
    iApply (implement_signed with "Hreport Hdrop []"); first by iApply read_method_integer.
    iApply (implement_method_index with "Hread Hretain Hcall").
    by iApply (implement_validation with "Hread Hfail Hwarn Hdrop").
  Qed.
End Methods.

Section Compatibility.
  Context {Σ : gFunctors} {W O E H : Type}.
  Variable m : indexed_integer W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Local Notation as_signed := (narrow (indexed_model m) CheckedSigned long_max).
  Local Notation narrow_api :=
    (Integral.narrow_spec (indexed_model m) runtime receiver CheckedSigned long_max).

  Lemma as_long_spec entry :
    unary_spec runtime receiver (signed m ReleaseFirst) entry ⊣⊢ narrow_api entry.
  Proof. apply unary_equivalent. exact (signed_long m). Qed.

  Lemma as_long_long_spec entry :
    unary_spec runtime receiver (signed m ReportFirst) entry ⊣⊢
    unary_spec runtime receiver (as_long_long m) entry.
  Proof. apply unary_equivalent. exact (signed_long_long m). Qed.

  Lemma as_long_long_refines entry :
    (forall x w, covers_failures m x w) ->
    unary_spec runtime receiver (signed m ReportFirst) entry -∗ narrow_api entry.
  Proof.
    intros Hcover. rewrite as_long_long_spec. apply unary_refines.
    intros x w. by apply narrow_iff.
  Qed.

  Lemma run_as_long_long entry p x w :
    covers_failures m x w ->
    unary_spec runtime receiver (signed m ReportFirst) entry -∗
    receiver p x -∗ runtime w None -∗
    run entry p (unary_post runtime receiver as_signed p x w).
  Proof.
    intros Hcover. rewrite as_long_long_spec.
    apply run_unary_as. by apply narrow_iff.
  Qed.
End Compatibility.
