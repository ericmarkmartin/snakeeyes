From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Floating DoubleConversion
  LongInput FloatWords FloatInput.
From SnakeEyes.Iris Require Import Contract Effects Methods Loan Realization.

Section Parsing.
  Context {Σ : gFunctors} {W O E D R : Type}.
  Variable m : scalar_input W O E D R.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable space : nat -> R -> iProp Σ.
  Local Notation result := (api_result O E).
  Local Notation request := (O * text)%type.
  Local Notation live := (success_refs hold).
  Local Notation q := (numbers m).
  Local Notation operation := (loan_operation runtime (λ a : request, hold a.1) hold).

  Variable read : binding Σ text (api_result D E * nat).
  Variable box : binding Σ D result.
  Variable report : binding Σ O E.
  Variable reserve : binding Σ nat (api_result R E).
  Variable retire : binding Σ R unit.

  Definition backend_spec : iProp Σ :=
    (□ ∀ data w, runtime w None -∗ run read data (λ answer,
      ∃ after, ⌜parse q true None data w answer.1 answer.2 after⌝ ∗
        runtime after (pending answer.1)))%I.

  Definition box_spec : iProp Σ :=
    (□ ∀ d w, runtime w None -∗ run_effect runtime box d (build (floats q) (BoxFloat d))
      w (λ out _, live out))%I.

  Definition report_spec : iProp Σ :=
    (□ ∀ x old w, hold x -∗ runtime w old -∗ run report x (λ e,
      ∃ after, ⌜invalid m x old w e after⌝ ∗ hold x ∗ runtime after (Some e)))%I.

  Definition reserve_spec : iProp Σ :=
    (□ ∀ n w, runtime w None -∗ run_effect runtime reserve n (scratch m n)
      w (λ out _, success_refs (space n) out))%I.

  Definition retire_spec : iProp Σ :=
    (□ ∀ n p err w, space n p -∗ runtime w err -∗ run retire p (λ _,
      ∃ after, ⌜free m p err w after⌝ ∗ runtime after err))%I.

  Definition diagnose x (Φ : result -> iProp Σ) := run report x (λ e, Φ (Raised e)).

  Definition finish_entry x expected (answer : api_result D E * nat) (Φ : result -> iProp Σ) :=
    if Nat.eqb answer.2 expected then
      match answer.1 with Returned d => run box d Φ | Raised e => Φ (Raised e) end
    else diagnose x Φ.

  Definition inner_entry : binding Σ request result.
  Proof.
    refine {| run := λ a Φ,
      if Nat.eqb (length (left_trim a.2)) 0 then diagnose a.1 Φ
      else run read (prefix (left_trim a.2)) (λ answer,
        finish_entry a.1 (length (core a.2)) answer Φ) |}.
    iIntros ([x data] Φ Ψ) "H Hk". cbn [fst snd]. destruct (Nat.eqb _ 0).
    - iApply (run_wand report with "H"). iIntros (e) "H". by iApply "Hk".
    - iApply (run_wand read with "H"). iIntros ([first pos]) "H".
      unfold finish_entry. cbn [fst snd]. destruct (Nat.eqb pos _).
      + destruct first; [by iApply (run_wand box with "H Hk")|by iApply "Hk"].
      + iApply (run_wand report with "H"). iIntros (e) "H". by iApply "Hk".
  Defined.

  Definition checked_entry (a : request) tmp (Φ : result -> iProp Σ) :=
    match cleaned a.2 with
    | Some bytes => run inner_entry (a.1,bytes) (λ out, run retire tmp (λ _, Φ out))
    | None => run retire tmp (λ _, diagnose a.1 Φ)
    end.

  Definition bytes_entry : binding Σ request result.
  Proof.
    refine {| run := λ a Φ,
      if marked a.2 then run reserve (S (length a.2)) (λ first,
        match first with
        | Returned tmp => checked_entry a tmp Φ
        | Raised e => Φ (Raised e)
        end)
      else run inner_entry a Φ |}.
    iIntros (a Φ Ψ) "H Hk". destruct (marked a.2);
      last by iApply (run_wand inner_entry with "H Hk").
    iApply (run_wand reserve with "H"). iIntros ([tmp|e]) "H"; last by iApply "Hk".
    unfold checked_entry. destruct (cleaned a.2).
    - iApply (run_wand inner_entry with "H"). iIntros (out) "H".
      iApply (run_wand retire with "H"). iIntros (_) "H". by iApply "Hk".
    - iApply (run_wand retire with "H"). iIntros (_) "H".
      iApply (run_wand report with "H"). iIntros (e) "H". by iApply "Hk".
  Defined.

  Lemma run_report x old w Φ :
    report_spec -∗ hold x -∗ runtime w old -∗
    (∀ out after, ⌜reject (invalid m x old) w out after⌝ -∗
      hold x -∗ live out -∗ runtime after (pending out) -∗ Φ out) -∗ diagnose x Φ.
  Proof.
    iIntros "#Hreport Hx Hw Hk". iApply (run_wand report with "(Hreport Hx Hw)").
    iIntros (e) "H". iDestruct "H" as (after He) "[Hx Hw]".
    iApply ("Hk" $! (Raised e) after with "[] Hx [] Hw"); last done.
    iPureIntro. by exists e.
  Qed.

  Lemma run_finish x expected first pos w Φ :
    box_spec -∗ report_spec -∗ hold x -∗ runtime w (pending first) -∗
    (∀ out after, ⌜finish m x expected first pos w out after⌝ -∗
      hold x -∗ live out -∗ runtime after (pending out) -∗ Φ out) -∗
    finish_entry x expected (first,pos) Φ.
  Proof.
    iIntros "#Hbox #Hreport Hx Hw Hk". unfold finish_entry, finish. cbn [fst snd].
    destruct (Nat.eqb pos expected); last by iApply (run_report with "Hreport Hx Hw Hk").
    destruct first as [d|e].
    - iApply (run_wand box with "(Hbox Hw)"). iIntros (out) "H".
      iDestruct "H" as (after Hb) "[Hlive Hw]". by iApply ("Hk" with "[//] Hx Hlive Hw").
    - by iApply ("Hk" $! (Raised e) w with "[//] Hx [] Hw").
  Qed.

  Lemma implement_inner :
    backend_spec -∗ box_spec -∗ report_spec -∗
    operation (λ a, inner m a.1 a.2) inner_entry.
  Proof.
    iIntros "#Hread #Hbox #Hreport !>" ([x data] w) "Hx Hw".
    rewrite /run_effect /inner. cbn [inner_entry run fst snd]. destruct (Nat.eqb _ 0).
    - iApply (run_report with "Hreport Hx Hw"). iIntros (out after Hr) "Hx Hy Hw".
      iExists after. by iFrame.
    - iApply (run_wand read with "(Hread Hw)"). iIntros ([first pos]) "H".
      iDestruct "H" as (mid Hparse) "Hw".
      iApply (run_finish with "Hbox Hreport Hx Hw"). iIntros (out after Hf) "Hx Hy Hw".
      iExists after. iFrame. iPureIntro. by exists first,pos,mid.
  Qed.

  Definition bytes_spec := operation (λ a, float_bytes m a.1 a.2).

  Theorem implement_bytes :
    backend_spec -∗ box_spec -∗ report_spec -∗ reserve_spec -∗ retire_spec -∗
    bytes_spec bytes_entry.
  Proof.
    iIntros "#Hread #Hbox #Hreport #Hreserve #Hretire !>" ([x data] w) "Hx Hw".
    iPoseProof (implement_inner with "Hread Hbox Hreport") as "#Hinner".
    rewrite /run_effect /float_bytes. cbn [bytes_entry run fst snd].
    destruct (marked data); last by iApply ("Hinner" $! (x,data) with "Hx Hw").
    iApply (run_wand reserve with "(Hreserve Hw)"). iIntros (first) "H".
    iDestruct "H" as (ready Hscratch) "[Hspace Hw]". destruct first as [tmp|e].
    2: { iExists ready. iFrame. iPureIntro. by exists (Raised e),ready. }
    unfold checked_entry. cbn [fst snd]. destruct (cleaned data) as [bytes|] eqn:Hclean.
    - iPoseProof ("Hinner" $! (x,bytes) with "Hx Hw") as "H".
      iApply (run_wand inner_entry with "H"). iIntros (out) "H".
      iDestruct "H" as (mid Hstep) "[[Hx Hy] Hw]".
      iApply (run_wand retire with "(Hretire Hspace Hw)"). iIntros (_) "H".
      iDestruct "H" as (after Hd) "Hw". iExists after. iFrame. iPureIntro.
      exists (Returned tmp),ready. split; first done. rewrite /checked Hclean. by exists mid.
    - iApply (run_wand retire with "(Hretire Hspace Hw)"). iIntros (_) "H".
      iDestruct "H" as (mid Hd) "Hw". iApply (run_report with "Hreport Hx Hw").
      iIntros (out after Hr) "Hx Hy Hw". iExists after. iFrame. iPureIntro.
      exists (Returned tmp),ready. split; first done. rewrite /checked Hclean. by exists mid.
  Qed.

  Lemma realize_inner :
    realizable read -> realizable box -> realizable report -> realizable inner_entry.
  Proof.
    iIntros (Hr Hb Hf [x data] Φ) "H".
    cbn [inner_entry run fst snd]. destruct (Nat.eqb _ 0).
    - iMod (Hf x _ with "H") as (e) "H". by iExists (Raised e).
    - iMod (Hr _ _ with "H") as ([first pos]) "H". unfold finish_entry. cbn [fst snd].
      destruct (Nat.eqb pos _).
      + destruct first as [d|e]; [by iApply Hb|by iExists (Raised e)].
      + iMod (Hf x _ with "H") as (e) "H". by iExists (Raised e).
  Qed.

  Theorem realize_bytes :
    realizable read -> realizable box -> realizable report ->
    realizable reserve -> realizable retire -> realizable bytes_entry.
  Proof.
    iIntros (Hr Hb Hf Ha Hd [x data] Φ) "H". have Hi := realize_inner Hr Hb Hf.
    cbn [bytes_entry run fst snd]. destruct (marked data); last by iApply Hi.
    iMod (Ha _ _ with "H") as ([tmp|e]) "H"; last by iExists (Raised e).
    unfold checked_entry. cbn [fst snd]. destruct (cleaned data) as [bytes|].
    - iMod (Hi (x,bytes) _ with "H") as (out) "H".
      iMod (Hd tmp _ with "H") as (_) "H". by iExists out.
    - iMod (Hd tmp _ with "H") as (_) "H".
      iMod (Hf x _ with "H") as (e) "H". by iExists (Raised e).
  Qed.
End Parsing.
