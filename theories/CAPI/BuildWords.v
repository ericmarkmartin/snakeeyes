From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text BuildValue BuildFormat.
From SnakeEyes.Iris Require Import Contract Effects BuildValue ObjectCall.
From SnakeEyes.CAPI Require Import Reference CString Binding ObjectCall BuildValue BuildFormat.

Section Words.
  Context `{!refinedcG Σ} {V W O E : Type}.
  Variable source : V -> list loc -> iProp Σ.
  Variable call : ((loc * Qp) * V) -> expr.
  Variable raw : binding Σ (text * list loc) val.

  (* The body reads the actual format string and the argument words.
     Its continuation can restore the exact bytes and the original
     cursor or argument list even when a result contains an exception. *)
  Definition reads_words : iProp Σ :=
    (□ ∀ p s v args Φ, cstring_fraction p.1 p.2 s -∗ source v args -∗
      run raw (s,args) (λ r, cstring_fraction p.1 p.2 s -∗ source v args -∗ Φ r) -∗
      WP call (p,v) {{ Φ }})%I.

  (* Some clients also test the returned pointer in C. Supporting
     that operation can require evidence about the physical allocation,
     which is independent of the abstract graph transition. *)
  Definition returns_words (extra : val -> iProp Σ) : iProp Σ :=
    (□ ∀ p s v args Φ, cstring_fraction p.1 p.2 s -∗ source v args -∗
      run raw (s,args) (λ r, cstring_fraction p.1 p.2 s -∗ source v args -∗ Φ r) -∗
      WP call (p,v) {{ r, extra r ∗ Φ r }})%I.

  Lemma forget_return extra :
    returns_words extra -∗ reads_words.
  Proof.
    iIntros "#Hfn !>" (p s v args Φ) "Hf Hv H".
    iPoseProof ("Hfn" with "Hf Hv H") as "H".
    iApply (wp_wand with "H"). by iIntros (r) "[_ $]".
  Qed.

  Lemma trivial_return :
    reads_words ⊣⊢ returns_words (λ _, emp%I).
  Proof.
    iSplit; last iApply forget_return.
    iIntros "#Hfn !>" (p s v args Φ) "Hf Hv H".
    iPoseProof ("Hfn" with "Hf Hv H") as "H".
    iApply (wp_wand with "H"). by iIntros (r) "$".
  Qed.

  Variable runtime : W -> option E -> iProp Σ.
  Variable owns : loc -> O -> iProp Σ.
  Local Notation entry := (owned_binding (E:=E) pointer_value owns raw).
  Local Notation client := (object_binding (E:=E) owns call).

  Lemma read_action p s v args action w (keep : iProp Σ) :
    reads_words -∗ cstring_fraction p.1 p.2 s -∗ source v args -∗
    run_effect runtime entry (s,args) action w (λ _ _, keep) -∗
    run_effect runtime client (p,v) action w
      (λ _ _, cstring_fraction p.1 p.2 s ∗ source v args ∗ keep).
  Proof.
    iIntros "#Hfn Hf Hv H". iApply ("Hfn" with "Hf Hv").
    iApply (run_wand raw with "H"). iIntros (r) "H Hf Hv".
    iDestruct "H" as (out) "[Href H]". iDestruct "H" as (after Hstep) "[Hk Hw]".
    iExists out. iFrame "Href". iExists after. by iFrame.
  Qed.

  Variable model : build_model W O E.
  Variable receiver : loc -> O -> iProp Σ.

  Theorem implements_words :
    reads_words -∗
    build_spec model runtime (live receiver) (live owns)
      (λ s how tags, ⌜accepts how tags s⌝)
      (λ vs args, ⌜vs = args⌝) entry -∗
    ∀ s, build_spec model runtime (live receiver) (live owns) (spelled s) source client.
  Proof.
    iIntros "#Hfn #Hapi" (s). iIntros "!>" (p v how args loans w Hcover) "[%Hs Hf] Hv Hl Hm Hw".
    iPoseProof ("Hapi" $! s args.*2.*1 how args loans w with "[//] [//] [//] Hl Hm Hw") as "H".
    iPoseProof (read_action p s v args.*2.*1 _ _ _ with "Hfn Hf Hv H") as "H".
    iApply (run_effect_wand with "H"). iIntros (out after _) "(Hf & Hv & _ & _ & Hl)".
    by iFrame.
  Qed.
End Words.
