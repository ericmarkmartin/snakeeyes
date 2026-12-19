From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects RequiredRead RequiredResult.
From SnakeEyes.Iris Require Import Contract Reference OptionalObject Loan Realization ObjectCall
  GuardedUnary EncodedResult.

Section Check.
  Context {Σ : gFunctors} {V P : Type}.
  Variable test : V -> bool -> iProp Σ.
  Variable inspect : P -> bool -> iProp Σ.
  Variable probe : binding Σ unit P.
  Variable report : binding Σ unit V.

  (* Test the indicator only when the returned handle is absent.
     A pending exception is preserved by returning the original value. *)
  Definition finish : binding Σ V V.
  Proof.
    refine {| run := λ v Φ,
      ((test v true ∗ Φ v) ∨
       (test v false ∗ run probe tt (λ p,
         (inspect p true ∗ Φ v) ∨ (inspect p false ∗ run report tt Φ))))%I |}.
    iIntros (v Φ Ψ) "[[Ht H]|[Ht H]] Hk".
    - iLeft. iFrame "Ht". by iApply "Hk".
    - iRight. iFrame "Ht". iApply (run_wand with "H"). iIntros (p) "[[Ht H]|[Ht H]]".
      + iLeft. iFrame "Ht". by iApply "Hk".
      + iRight. iFrame "Ht". by iApply (run_wand with "H Hk").
  Defined.

  Lemma realize_finish : realizable probe -> realizable report -> realizable finish.
  Proof.
    iIntros (Hp Hr v Φ) "[[_ H]|[_ H]]"; first by iExists v.
    iMod (Hp tt _ with "H") as (p) "[[_ H]|[_ H]]"; first by iExists v.
    by iApply Hr.
  Qed.

  Context {W O E H : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable owns : H -> O -> iProp Σ.
  Variable missing : W -> E -> W -> Prop.
  Local Notation strong := (optional_owned denotes owns).

  Definition report_spec :=
    (□ ∀ w,runtime w None -∗ run report tt (λ v,⌜denotes v None⌝ ∗
      ∃ e t,⌜missing w e t⌝ ∗ runtime t (Some e)))%I.

  Variable action : effect W (option O) E.
  Local Notation repaired := (required action missing).

  Lemma run_finish s out t v :
    action s out t ->
    test_spec denotes owns test -∗ indicator_spec runtime inspect probe -∗ report_spec -∗
    strong (encode_result id None out).1 v -∗ runtime t (pending out) -∗
    run finish v (owned_post runtime denotes owns (repaired s)).
  Proof.
    iIntros (Hstep) "#Htest #Hprobe #Hreport Href Hw".
    iDestruct ("Htest" with "Href") as "[Ht Href]". destruct out as [[x|]|e].
    - iLeft. iFrame "Ht". iExists (Returned x),t. iSplit; last by iFrame.
      iPureIntro. by apply hit.
    - iRight. iFrame "Ht". iApply (run_wand with "(Hprobe Hw)").
      iIntros (p) "[Ht Hw]". iRight. iFrame "Ht".
      iApply (run_wand with "(Hreport Hw)"). iIntros (r) "[Hr H]".
      iDestruct "H" as (e u Hmiss) "Hw". iExists (Raised e),u. iSplit; last by iFrame.
      iPureIntro. exact (repair _ _ _ _ _ _ Hstep Hmiss).
    - iRight. iFrame "Ht". iApply (run_wand with "(Hprobe Hw)").
      iIntros (p) "[Ht Hw]". iLeft. iFrame "Ht".
      iExists (Raised e),t. iSplit; last by iFrame. iPureIntro. apply error. by left.
  Qed.

  Context {A : Type}.
  Variable first : binding Σ A V.
  Definition checked := loan_binding first finish.

  (* Use the exact postcondition of the first call. Its precondition
     need only hold at this particular argument and initial world. *)
  Theorem run_checked (frame : iProp Σ) arg s :
    test_spec denotes owns test -∗ indicator_spec runtime inspect probe -∗ report_spec -∗
    run first arg (λ v,frame ∗ ∃ out t,⌜action s out t⌝ ∗
      strong (encode_result id None out).1 v ∗ runtime t (pending out)) -∗
    run checked arg (λ v,frame ∗ owned_post runtime denotes owns (repaired s) v).
  Proof.
    iIntros "Htest Hprobe Hreport H".
    iApply (run_wand first with "H"). iIntros (v) "[Hframe H]".
    iDestruct "H" as (out t Hstep) "[Href Hw]".
    iPoseProof (run_finish s out t v Hstep with "Htest Hprobe Hreport Href Hw") as "H".
    iApply (run_wand finish with "H"). iIntros (r) "$". iExact "Hframe".
  Qed.
End Check.

Section Guard.
  Context {Σ : gFunctors} {W O E A X H V P : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable input : A -> X -> iProp Σ.
  Variable condition : W -> X -> Prop.
  Variable action : X -> effect W (option O) E.
  Variable denotes : V -> option H -> Prop.
  Variable owns : H -> O -> iProp Σ.
  Variable missing : W -> E -> W -> Prop.
  Local Notation evidence := (λ out : api_result (option O) E,
    optional_owned denotes owns (encode_result id None out).1).
  Variable first : binding Σ A V.
  Variable test : V -> bool -> iProp Σ.
  Variable inspect : P -> bool -> iProp Σ.
  Variable probe : binding Σ unit P.
  Variable report : binding Σ unit V.

  Theorem guarded :
    guarded_unary runtime input condition action (logical evidence first) -∗
    test_spec denotes owns test -∗ indicator_spec runtime inspect probe -∗
    report_spec report runtime denotes missing -∗
    guarded_unary runtime input condition (λ x,required (action x) missing)
      (owned_binding denotes owns (checked test inspect probe report first)).
  Proof.
    rewrite guarded_equiv. iIntros "#Hcall #Htest #Hprobe #Hreport !>" (a x s Hv) "Ha Hw".
    iPoseProof (run_checked test inspect probe report runtime denotes owns missing
      (action x) first (input a x) a s with "Htest Hprobe Hreport (Hcall [//] Ha Hw)") as "H".
    iApply (run_wand (checked test inspect probe report first) with "H").
    iIntros (v) "[Ha H]". iDestruct "H" as (out t Hr) "H".
    iEval (rewrite -result_reference_equiv) in "H". iDestruct "H" as "[Href Hw]".
    iExists out. iFrame "Href". iExists t. by iFrame.
  Qed.
End Guard.
