From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text BufferLayout BufferExports
  BufferAccess ParseUnits ParseStrings.
From SnakeEyes.Iris Require Import Contract BufferAccess ParseUnits ParseSimple ParseStrings.
Local Open Scope Z_scope.

Section Binary.
  Context {Σ : gFunctors} {W O B K T E H D : Type}.
  Variable m : string_model W O B K T E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable has_count : D -> bool.
  Variable cells : D -> option (write B) -> iProp Σ.

  Definition unit_of d := Format Binary (has_count d).
  Definition slot a d (s : cell_state (write B)) :=
    (⌜a = unit_of d⌝ ∗
      match s with
      | Unchanged | Refused => cells d None
      | Stored y => cells d (Some y)
      | Disposed _ => False
      end)%I.
  Definition published d key := cells d (Some (Some key,None)).
  Definition reset d := cells d (Some cleared).

  Variable count : binding Σ (D * Z) unit.
  Variable scan : binding Σ B Z.
  Variable error : binding Σ H E.

  Definition count_spec :=
    (□ ∀ d key n, ⌜has_count d = true⌝ -∗ published d key -∗
      run count (d,n) (λ _, cells d (Some (Some key,Some n))))%I.
  Definition scan_spec :=
    (□ ∀ key w, ⌜∃ first, strlen m w key = Some first⌝ -∗ runtime w None -∗
      run scan key (λ first, ⌜strlen m w key = Some first⌝ ∗ runtime w None))%I.
  Definition error_spec :=
    (□ ∀ h x w, receiver h x -∗ runtime w None -∗ run error h (λ e,
      ∃ after, ⌜report m EmbeddedByteZero x w e after⌝ ∗
        receiver h x ∗ runtime after (Some e)))%I.

  (* The count is the one captured by the temporary view. Only y
     scans the bytes, and it does so after releasing that view. *)
  Definition finish : binding Σ (D * H * B * Z) (unit_result (write B) E).
  Proof.
    refine {| run := λ a Φ,
      let '(((d,h),key),n) := a in
      if has_count d then run count (d,n) (λ _, Φ (ParseStrings.complete (Some key,Some n)))
      else run scan key (λ z,
        if z =? n then Φ (ParseStrings.complete (Some key,None))
        else run error h (λ e, Φ (stop (Some (Some key,None)) e))) |}.
    iIntros ([[[d h] key] n] Φ Ψ) "H Hk".
    destruct (has_count d); iApply (run_wand with "H").
    - iIntros (_) "H". by iApply "Hk".
    - iIntros (z) "H". destruct (z =? n); first by iApply "Hk".
      iApply (run_wand with "H"). iIntros (e) "H". by iApply "Hk".
  Defined.

  Local Notation model := (borrowed_strings m).
  Local Notation visit_post := (ParseUnits.visit_post model runtime receiver slot no_cleanup).

  Lemma run_finish d h x w key n ready :
    permitted m (unit_of d) x w -> borrow m x w (Returned (key,n)) ready ->
    count_spec -∗ scan_spec -∗ error_spec -∗
    published d key -∗ receiver h x -∗ runtime ready None -∗
    run finish (d,h,key,n) (visit_post d h (unit_of d) x w).
  Proof.
    iIntros (Hsafe Hb) "#Hcount #Hscan #Herror Hd Hh Hw".
    rewrite /finish /unit_of /=. destruct (has_count d) eqn:Hcount.
    - iApply (run_wand with "(Hcount [//] Hd)"). iIntros (_) "Hd".
      iExists ready. iSplit.
      { iPureIntro. exists (Returned (key,n)),ready. done. }
      rewrite /receipt /slot /unit_of /= Hcount. by iFrame.
    - rewrite /unit_of Hcount in Hsafe. have Hok := Hsafe key n ready Hb.
      iApply (run_wand with "(Hscan [//] Hw)"). iIntros (z) "[%Hz Hw]".
      destruct (z =? n) eqn:Heq.
      + iExists ready. iSplit.
        { iPureIntro. exists (Returned (key,n)),ready. split; first done.
          by rewrite /finish_bytes /= Hz Heq. }
        rewrite /receipt /slot /unit_of /= Hcount. by iFrame.
      + iApply (run_wand with "(Herror Hh Hw)"). iIntros (e) "H".
        iDestruct "H" as (after Herr) "[Hh Hw]". iExists after. iSplit.
        { iPureIntro. exists (Returned (key,n)),ready. split; first done.
          rewrite /finish_bytes /= Hz Heq. by exists e. }
        rewrite /slot /unit_of /= Hcount. by iFrame.
  Qed.

  Context {P N : Type}.
  Variable integer : N -> Z -> Prop.
  Variable space cleared_view : P -> iProp Σ.
  Variable fields : P -> issued T O B -> iProp Σ.
  Variable ticket : T -> export_view O B -> iProp Σ.
  Variable has_release : binding Σ H bool.
  Variable reject : binding Σ H E.
  Variable get : binding Σ (H * P * N) (api_result (issued T O B) E).
  Variable drop : binding Σ P unit.
  Variable zero : N.
  Variable clear : binding Σ D unit.
  Variable store : D -> binding Σ B unit.

  Definition clear_spec := (□ ∀ d, cells d None -∗ run clear d (λ _, reset d))%I.
  Definition store_spec :=
    (□ ∀ d key, reset d -∗ run (store d) key (λ _, published d key))%I.

  (* The local descriptor p is borrowed for the duration of this unit.
     The binding returns it even when a callback sets an exception. *)
  Definition visit : binding Σ (D * H) (unit_result (write B) E).
  Proof.
    refine {| run := λ a Φ, (∀ p, space p -∗
      run clear a.1 (λ _,
        run (borrow_into has_release reject get drop zero (store a.1)) (a.2,p) (λ out,
          space p ∗ match out with
          | Returned (key,n) => run finish (a.1,a.2,key,n) Φ
          | Raised e => Φ (stop (Some cleared) e)
          end)))%I |}.
    iIntros (a Φ Ψ) "H Hk". iIntros (p) "Hp".
    iApply (run_wand with "(H Hp)"). iIntros (_) "H".
    iApply (run_wand with "H"). iIntros ([[key n]|e]) "[$ H]"; last by iApply "Hk".
    by iApply (run_wand with "H Hk").
  Defined.

  Theorem implement_binary :
    integer zero 0 -> (forall p, cleared_view p -∗ space p) ->
    source_check m runtime receiver has_release -∗ reject_spec m runtime receiver reject -∗
    acquire_spec (exports m) runtime receiver integer space fields ticket get -∗
    release_spec (exports m) runtime cleared_view fields ticket drop -∗
    clear_spec -∗ store_spec -∗ count_spec -∗ scan_spec -∗ error_spec -∗
    visit_spec_for model runtime receiver slot visit no_cleanup (permitted m).
  Proof.
    iIntros (Hz Hspace) "#Htest #Hreject #Hget #Hdrop #Hclear #Hstore #Hcount #Hscan #Herr".
    iIntros "!>" (d h a x w Hsafe) "[-> Hd] Hh Hw". iIntros (p) "Hp".
    iApply (run_wand with "(Hclear Hd)"). iIntros (_) "Hd".
    iPoseProof (implement_into m runtime receiver integer space cleared_view fields ticket
      has_release reject get drop zero (store d) (reset d) (published d) Hz Hspace
      with "Htest Hreject Hget Hdrop []") as "#Hb".
    { iIntros "!>" (key) "Hd". by iApply "Hstore". }
    iApply (run_wand with "(Hb Hh Hp Hd Hw)"). iIntros ([[key n]|e]) "[H Hd]";
      iDestruct "H" as (ready Hborrow) "([Hh Hp] & Hw)"; iFrame "Hp".
    - iApply (run_finish d h x w key n ready Hsafe Hborrow with "Hcount Hscan Herr Hd Hh Hw").
    - iExists ready. iSplit.
      { iPureIntro. exists (Raised e),ready. done. }
      rewrite /slot /=. by iFrame.
  Qed.
End Binary.
