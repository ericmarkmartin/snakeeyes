From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects BufferLayout BufferExports BufferAccess
  BufferScope.
From SnakeEyes.Iris Require Import Contract Effects Methods Loan Publication BufferAccess
  Scratch Realization.
Local Open Scope Z_scope.

Section Simple.
  Context {Σ : gFunctors} {W O B K T E P N A : Type}.
  Variable m : access_model W O B K T E.
  Variable report : O -> E -> W -> E -> W -> Prop.
  Variable work : issued T O B -> effect W A E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable live : A -> iProp Σ.
  Variable integer : N -> Z -> Prop.
  Variable space cleared : P -> iProp Σ.
  Variable fields : P -> issued T O B -> iProp Σ.
  Variable ticket : T -> export_view O B -> iProp Σ.
  Local Notation view := (issued T O B).
  Local Notation result := (api_result A E).
  Local Notation handle := (logical_handle hold).
  Local Notation get_spec := (acquire_spec m runtime handle integer space fields ticket).
  Local Notation close_spec := (release_spec m runtime cleared fields ticket).

  Variable zero : N.
  Variable get : binding Σ (O * P * N) (api_result view E).
  Variable close : binding Σ P unit.
  Variable refuse : binding Σ O E.
  Variable worker : binding Σ (P * view) result.

  Definition report_spec :=
    (□ ∀ x old w, hold x -∗ runtime w (Some old) -∗ run refuse x (λ e,
      ∃ after, ⌜report x old w e after⌝ ∗ hold x ∗ runtime after (Some e)))%I.

  (* A worker can read a simple contiguous buffer. It must return the
     complete active descriptor, including its distinct export ticket,
     even if it raises. *)
  Definition simple (a : P * view) :=
    (active fields ticket a.1 a.2 ∗ ⌜contiguous c_order (layout (contents a.2)) = true⌝)%I.
  Definition worker_spec := loan_operation runtime simple live (λ a, work a.2) worker.

  Definition simple_in : binding Σ (O * P) result.
  Proof.
    refine {| run := λ arg Φ, run get (arg.1,arg.2,zero) (λ reply,
      match reply with
      | Returned i => run worker (arg.2,i) (λ r, run close arg.2 (λ _, Φ r))
      | Raised _ => run refuse arg.1 (λ e, Φ (Raised e))
      end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros ([i|old]) "H"; iApply (run_wand with "H").
    - iIntros (r) "H". iApply (run_wand with "H"). iIntros (_) "H". by iApply "Hk".
    - iIntros (e) "H". by iApply "Hk".
  Defined.

  Lemma implement_in :
    integer zero 0 -> (forall p, cleared p -∗ space p) ->
    get_spec get -∗ close_spec close -∗ report_spec -∗ worker_spec -∗
    loan_operation runtime (local_input space hold) live
      (λ a, with_simple m report work a.1) simple_in.
  Proof.
    iIntros (Hz Hopen) "#Hget #Hclose #Hreport #Hworker !>". iIntros ([x p] w) "[Hx Hp] Hw".
    iPoseProof (acquire_simple m runtime handle integer space fields ticket get x p zero x w
      Hz with "Hget [Hx] Hp Hw") as "H"; first by iFrame.
    iApply (run_wand get with "H"). iIntros (r) "([_ Hx] & H & %Hlayout)".
    iDestruct "H" as (ready Hg) "[Hw Hdesc]". destruct r as [i|old].
    - iApply (run_wand worker with "(Hworker [Hdesc] Hw)"); first by iFrame.
      iIntros (out) "H". iDestruct "H" as (mid Hstep) "[[[Hdesc _] Hy] Hw]".
      iApply (run_wand close with "(Hclose Hdesc Hw)"). iIntros (_) "[Hp H]".
      iDestruct "H" as (after Hd) "Hw". iDestruct (Hopen with "Hp") as "Hp".
      iExists after. iFrame. iPureIntro. exists (Returned i),ready. split; first done.
      by exists mid.
    - iApply (run_wand refuse with "(Hreport Hx Hw)"). iIntros (e) "H".
      iDestruct "H" as (after Hr) "[Hx Hw]". iExists after. iFrame.
      iPureIntro. exists (Raised old),ready. split; first done. by exists e.
  Qed.

  Variable reserve : binding Σ unit P.
  Variable retire : binding Σ P unit.
  Definition simple_entry := with_scratch reserve retire simple_in.

  Theorem implement_simple :
    integer zero 0 -> (forall p, cleared p -∗ space p) ->
    workspace space reserve -∗ disposal space retire -∗
    get_spec get -∗ close_spec close -∗ report_spec -∗ worker_spec -∗
    loan_operation runtime hold live (with_simple m report work) simple_entry.
  Proof.
    iIntros (Hz Hopen) "Hr Hd Hg Hclose Hreport Hworker".
    iApply (implement_scratch space reserve retire runtime hold live _ _ with "Hr Hd").
    by iApply (implement_in Hz Hopen with "Hg Hclose Hreport Hworker").
  Qed.

  Lemma realize_simple :
    realizable reserve -> realizable get -> realizable worker -> realizable close ->
    realizable refuse -> realizable retire -> realizable simple_entry.
  Proof.
    intros Hr Hg Hw Hclose Hreport Hd.
    apply realize_scratch; [done| |done].
    iIntros ([x p] Φ) "H". iMod (Hg (x,p,zero) _ with "H") as ([i|e]) "H".
    - iMod (Hw (p,i) _ with "H") as (out) "H".
      iMod (Hclose p _ with "H") as (_) "H". by iExists out.
    - iMod (Hreport x _ with "H") as (err) "H". by iExists (Raised err).
  Qed.
End Simple.
