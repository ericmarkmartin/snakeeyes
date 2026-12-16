From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Codecs BufferLayout BufferExports
  BufferAccess BufferSnapshot BufferKeep.
From SnakeEyes.Iris Require Import Contract Effects Methods Loan Publication LengthConversion
  BufferAccess Scratch BufferScope BufferSnapshot Realization StorageRead.
Local Open Scope Z_scope.

Section Keep.
  Context {Σ : gFunctors} {W O B K T E P N A : Type}.
  Variable m : access_model W O B K T E.
  Variable cm : codec_model W O E.
  Variable image : W -> issued T O B -> option text.
  Variable report : O -> E -> W -> E -> W -> Prop.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable use : O -> text -> effect W A E.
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
  Local Notation loan := (simple fields ticket).

  Variable zero : N.
  Variable reserve : binding Σ unit P.
  Variable retire : binding Σ P unit.
  Variable get : binding Σ (O * P * N) (api_result view E).
  Variable close : binding Σ P unit.
  Variable refuse : binding Σ O E.
  Variable make : binding Σ text (api_result O E).
  Variable drop : binding Σ O unit.
  Variable worker : binding Σ (O * text) result.
  Local Notation sample := (copy_entry (P := P) image runtime make).

  Definition services :=
    (workspace space reserve ∗ disposal space retire ∗
      acquire_spec m runtime handle integer space fields ticket get ∗
      release_spec m runtime cleared fields ticket close ∗
      report_spec report runtime hold refuse ∗ readable image runtime fields ticket ∗
      make_spec cm runtime hold make)%I.

  Definition worker_spec :=
    loan_operation runtime (λ a, hold a.1) live (λ a, use a.1 a.2) worker.

  Definition retained_entry : binding Σ (O * P * view) result.
  Proof.
    refine {| run := λ a Φ, run sample (a.1.2,a.2) (λ first,
      match first with
      | Raised e => run close a.1.2 (λ _, Φ (Raised e))
      | Returned (tmp,data) => run worker (a.1.1,data) (λ out,
          run close a.1.2 (λ _, run drop tmp (λ _, Φ out)))
      end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand sample with "H"). iIntros ([[tmp data]|e]) "H".
    - iApply (run_wand worker with "H"). iIntros (out) "H".
      iApply (run_wand close with "H"). iIntros (_) "H".
      iApply (run_wand drop with "H"). iIntros (_) "H". by iApply "Hk".
    - iApply (run_wand close with "H"). iIntros (_) "H". by iApply "Hk".
  Defined.

  (* Both paths return a cleared descriptor. If the byte copy succeeds
     its independent root is available until the close callback returns,
     including when the worker has installed an exception. *)
  Lemma implement_retained x p i w :
    release_spec m runtime cleared fields ticket close -∗
    readable image runtime fields ticket -∗ make_spec cm runtime hold make -∗
    drop_value_spec runtime hold release drop -∗ worker_spec -∗
    hold x -∗ loan (p,i) -∗ runtime w None -∗
    run_effect runtime retained_entry (x,p,i) (keep_copy m cm image release use x i)
      w (λ out _, hold x ∗ cleared p ∗ success_refs live out).
  Proof.
    iIntros "#Hclose #Hread #Hmake #Hdrop #Hwork Hx Hview Hw".
    iPoseProof (implement_copy cm image runtime hold fields ticket make
      with "Hread Hmake") as "#Hcopy".
    iPoseProof ("Hcopy" $! (p,i) with "Hview Hw") as "H".
    iApply (run_wand sample with "H"). iIntros (first) "H".
    iDestruct "H" as (copied Hsample) "[[[Hdesc _] Htmp] Hw]". destruct first as [[tmp data]|e].
    - iPoseProof ("Hwork" $! (x,data) with "Hx Hw") as "H".
      iApply (run_wand worker with "H"). iIntros (out) "H".
      iDestruct "H" as (mid Hstep) "[[Hx Hout] Hw]".
      iApply (run_wand close with "(Hclose Hdesc Hw)"). iIntros (_) "[Hp H]".
      iDestruct "H" as (closed Hc) "Hw".
      iApply (run_wand drop with "(Hdrop Htmp Hw)"). iIntros (_) "H".
      iDestruct "H" as (after Hd) "Hw". iExists after. iFrame. iPureIntro.
      exists (Returned (tmp,data)),copied. split; first done. exists closed.
      split; last done. by exists mid.
    - iApply (run_wand close with "(Hclose Hdesc Hw)"). iIntros (_) "[Hp H]".
      iDestruct "H" as (after Hc) "Hw". iExists after. iFrame. iPureIntro.
      by exists (Raised e),copied.
  Qed.

  Definition acquire_entry : binding Σ (O * P) result.
  Proof.
    refine {| run := λ a Φ, run get (a.1,a.2,zero) (λ answer,
      match answer with
      | Returned i => run retained_entry (a.1,a.2,i) Φ
      | Raised _ => run refuse a.1 (λ e, Φ (Raised e))
      end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand get with "H"). iIntros ([i|e]) "H".
    - by iApply (run_wand retained_entry with "H Hk").
    - iApply (run_wand refuse with "H"). iIntros (err) "H". by iApply "Hk".
  Defined.

  Definition copy_binding := with_scratch reserve retire acquire_entry.

  Theorem implement_copy_binding :
    integer zero 0 -> (forall p, cleared p -∗ space p) ->
    services -∗ drop_value_spec runtime hold release drop -∗ worker_spec -∗
    loan_operation runtime hold live (with_copy m cm image report release use) copy_binding.
  Proof.
    iIntros (Hz Hspace) "(Hr & Hd & #Hg & #Hc & #Hf & #Hread & #Hmake) #Hdrop #Hwork".
    iApply (implement_scratch space reserve retire runtime hold live _ _ with "Hr Hd").
    iIntros "!>" ([x p] w) "[Hx Hp] Hw".
    iPoseProof (acquire_simple m runtime handle integer space fields ticket get x p zero x w
      Hz with "Hg [Hx] Hp Hw") as "H"; first by iFrame.
    iApply (run_wand get with "H"). iIntros (answer) "([_ Hx] & H & %Hlayout)".
    iDestruct "H" as (ready Hget) "[Hw Hdesc]". destruct answer as [i|old].
    - iPoseProof (implement_retained x p i ready with
        "Hc Hread Hmake Hdrop Hwork Hx [Hdesc] Hw") as "H"; first by iFrame.
      iApply (run_wand retained_entry with "H"). iIntros (out) "H". iDestruct "H" as (after Hstep) "[[Hx [Hp Hout]] Hw]".
      iDestruct (Hspace with "Hp") as "Hp". iExists after. iFrame. iPureIntro.
      by exists (Returned i),ready.
    - iApply (run_wand refuse with "(Hf Hx Hw)"). iIntros (e) "H".
      iDestruct "H" as (after Hreport) "[Hx Hw]". iExists after. iFrame. iPureIntro.
      exists (Raised old),ready. split; first done. by exists e.
  Qed.

  Lemma realize_sample : realizable make -> realizable sample.
  Proof.
    iIntros (Hm a Φ) "H".
    iMod (realize_storage_read runtime (λ w (a : P * view), image w a.2) a _
      with "H") as (data) "H".
    iMod (Hm data _ with "H") as (out) "H". by iExists _.
  Qed.

  Theorem realize_copy_binding :
    realizable reserve -> realizable retire -> realizable get -> realizable close ->
    realizable refuse -> realizable make -> realizable drop -> realizable worker ->
    realizable copy_binding.
  Proof.
    intros Hr Hd Hg Hc Hf Hm Hdrop Hwork.
    apply realize_scratch; [done| |done].
    iIntros ([x p] Φ) "H". iMod (Hg (x,p,zero) _ with "H") as ([i|old]) "H".
    - iMod (realize_sample Hm (p,i) _ with "H") as ([[tmp data]|e]) "H".
      + iMod (Hwork (x,data) _ with "H") as (out) "H".
        iMod (Hc p _ with "H") as (_) "H". iMod (Hdrop tmp _ with "H") as (_) "H".
        by iExists out.
      + iMod (Hc p _ with "H") as (_) "H". by iExists (Raised e).
    - iMod (Hf x _ with "H") as (e) "H". by iExists (Raised e).
  Qed.
End Keep.
