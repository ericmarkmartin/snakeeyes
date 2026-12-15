From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs ByteEscape.
From SnakeEyes.Iris Require Import Contract.

Section ByteEscape.
  Context {Σ : gFunctors} {W O E B H : Type}.
  Variable model : escape_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable source : B -> text -> iProp Σ.
  Variable errors : H -> option text -> iProp Σ.
  Local Notation result := (api_result O E).

  Definition decode_spec (entry : binding Σ (B * H) result) :=
    unary_spec runtime (λ p arg, source p.1 arg.1 ∗ errors p.2 arg.2)%I
      (λ arg, decode model arg.1 arg.2) entry.

  Definition yields data (out : result) after :=
    match out with
    | Returned obj => buffer (codecs model) Bytes after obj = Some data
    | Raised _ => True
    end.

  Lemma run_parsed entry b h input name data alert w :
    unescape (handling name) input = Parsed data alert ->
    decode_spec entry -∗ source b input -∗ errors h name -∗ runtime w None -∗
    run entry (b,h) (λ out, source b input ∗ errors h name ∗
      ∃ after, runtime after (pending_error out) ∗ ⌜yields data out after⌝)%I.
  Proof.
    iIntros (Hparse) "#Hapi Hb Hh Hw".
    iPoseProof ("Hapi" $! (b,h) (input,name) w with "[Hb Hh] Hw") as "Hcall"; first by iFrame.
    iApply (run_wand with "Hcall"). iIntros (out) "H".
    iDestruct "H" as (after Hout) "(($ & $) & Hw)".
    iExists after. iFrame. iPureIntro. destruct out as [obj|]; last done.
    destruct (decoded model input name w obj after Hout) as (s & why & Hs & Hb).
    rewrite Hparse in Hs. by injection Hs as -> _.
  Qed.
End ByteEscape.
