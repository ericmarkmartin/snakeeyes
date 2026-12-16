From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Integral LongConversion LongInput.
From SnakeEyes.Iris Require Import Contract Effects Methods LengthConversion Realization.

Section Checks.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable m : input_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation result := (api_result O E).
  Local Notation request := (subject O * text)%type.
  Local Notation live := (success_refs hold).
  Local Notation q := (parser m).
  Local Notation release_spec := (drop_value_spec runtime hold (release q)).

  (* The parser sees an immutable logical byte sequence. A binding
     backed by borrowed storage must justify that snapshot separately.
     The position is part of its answer on both exits. *)
  Variable read : binding Σ text (result * option nat).
  Variable drop : binding Σ O unit.
  Variable report : binding Σ (O * diagnostic O) result.

  Definition parse_spec : iProp Σ :=
    (□ ∀ data w, runtime w None -∗
      run read data (λ r, ∃ after, ⌜from_string q data 10 w r.1 after r.2⌝ ∗
        live r.1 ∗ runtime after (pending r.1)))%I.

  Definition report_spec : iProp Σ :=
    (□ ∀ s data err w, hold (source s) -∗ runtime w err -∗
      run_effect runtime report (source s,describe s data)
        (reject (diagnose m (describe s data) err)) w (λ _ _, hold (source s)))%I.

  Definition stage s : iProp Σ :=
    match s with ByteString _ => emp | Transformed _ tmp => hold tmp end.

  Definition finish (s : subject O) data first written (Φ : result -> iProp Σ) :=
    if accept data first written then Φ first else
    let invalid := run report (source s,describe s data) Φ in
    match first with
    | Returned tmp => run drop tmp (λ _, invalid)
    | Raised _ => invalid
    end.

  Definition checked_entry : binding Σ request result.
  Proof.
    refine {| run := λ a Φ, run read (prefix a.2) (λ r,
      let done := finish a.1 a.2 r.1 r.2 Φ in
      match a.1 with ByteString _ => done | Transformed _ tmp => run drop tmp (λ _,done) end) |}.
    iIntros ([s data] Φ Ψ) "H Hk". iApply (run_wand read with "H").
    iIntros ([first written]) "H". cbn [fst snd].
    destruct s as [x|x tmp]; last (iApply (run_wand drop with "H"); iIntros (_) "H").
    all: unfold finish; destruct (accept data first written); first by iApply "Hk".
    all: destruct first; last by iApply (run_wand report with "H Hk").
    all: iApply (run_wand drop with "H"); iIntros (_) "H"; by iApply (run_wand report with "H Hk").
  Defined.

  Definition checked_spec (entry : binding Σ request result) : iProp Σ :=
    (□ ∀ s data w, hold (source s) -∗ stage s -∗ runtime w None -∗
      run_effect runtime entry (s,data) (whole m s data) w
        (λ out _, hold (source s) ∗ live out))%I.

  Lemma run_finish s data first written w Φ :
    release_spec drop -∗ report_spec -∗ hold (source s) -∗ live first -∗
    runtime w (pending first) -∗
    (∀ out after, ⌜check m s data first written w out after⌝ -∗
      hold (source s) -∗ live out -∗ runtime after (pending out) -∗ Φ out) -∗
    finish s data first written Φ.
  Proof.
    iIntros "#Hdrop #Hreport Hx Hfirst Hw Hk".
    unfold finish, check. destruct (accept data first written).
    - by iApply ("Hk" $! first w with "[//] Hx Hfirst Hw").
    - destruct first as [tmp|old].
      + iApply (run_wand drop with "(Hdrop Hfirst Hw)"). iIntros (_) "H".
        iDestruct "H" as (mid Hd) "Hw".
        iApply (run_wand report with "(Hreport Hx Hw)"). iIntros (out) "H".
        iDestruct "H" as (after Hreport) "[Hx Hw]". destruct Hreport as (e & -> & Hreport).
        iApply ("Hk" $! (Raised e) after with "[] Hx [] Hw"); last done.
        iPureIntro. exists mid. split; first done. by exists e.
      + iApply (run_wand report with "(Hreport Hx Hw)"). iIntros (out) "H".
        iDestruct "H" as (after Hreport) "[Hx Hw]". destruct Hreport as (e & -> & Hreport).
        iApply ("Hk" $! (Raised e) after with "[] Hx [] Hw"); last done.
        iPureIntro. by exists e.
  Qed.

  Lemma run_ascii s err w (Φ : iProp Σ) :
    release_spec drop -∗ stage s -∗ runtime w err -∗
    (∀ after, ⌜release_ascii m s err w after⌝ -∗ runtime after err -∗ Φ) -∗
    match s with ByteString _ => Φ | Transformed _ tmp => run drop tmp (λ _, Φ) end.
  Proof.
    iIntros "#Hdrop Hs Hw Hk". destruct s as [x|x tmp].
    - by iApply ("Hk" $! w with "[//] Hw").
    - iApply (run_wand drop with "(Hdrop Hs Hw)"). iIntros (_) "H".
      iDestruct "H" as (after Hd) "Hw". by iApply ("Hk" with "[//] Hw").
  Qed.

  Theorem implement_checked :
    parse_spec -∗ release_spec drop -∗ report_spec -∗ checked_spec checked_entry.
  Proof.
    iIntros "#Hread #Hdrop #Hreport !>" (s data w) "Hx Hs Hw".
    iApply (run_wand read with "(Hread Hw)"). iIntros ([first written]) "H".
    iDestruct "H" as (mid Hp) "[Hfirst Hw]". cbn [fst snd].
    iApply (run_ascii s (pending first) mid _ with "Hdrop Hs Hw").
    iIntros (ready Hd) "Hw".
    iApply (run_finish s data first written ready _ with "Hdrop Hreport Hx Hfirst Hw").
    iIntros (out after Hcheck) "Hx Hout Hw". iExists after. iFrame.
    iPureIntro. by exists first,written,mid,ready.
  Qed.

  Lemma realize_checked :
    realizable read -> realizable drop -> realizable report -> realizable checked_entry.
  Proof.
    iIntros (Hr Hd Hreport [s data] Φ) "H".
    iMod (Hr (prefix data) _ with "H") as ([first written]) "H".
    destruct s as [x|x tmp]; last iMod (Hd tmp _ with "H") as (_) "H".
    all: cbn [fst snd]; unfold finish; destruct (accept data first written); first by iExists first.
    all: destruct first as [y|e]; last by iApply Hreport.
    all: iMod (Hd y _ with "H") as (_) "H"; by iApply Hreport.
  Qed.
End Checks.
