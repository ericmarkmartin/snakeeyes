From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text ParseUnits PathConversion
  PathGraph PathCodec PathTuple PathSchedule.
From SnakeEyes.Iris Require Import Contract ParseUnits PathConversion ParseConverters.

(* The same reduction applies to a private tuple representation, to its
   public wrapper and to the Caesium client using physical destinations. *)
Section Triple.
  Context {Σ : gFunctors} {H F C L S : Type}.
  Variable runtime : scene -> option nat -> iProp Σ.
  Variable receive : H -> nat -> iProp Σ.
  Variable absent : H.
  Variable saved : L -> S -> iProp Σ.
  Variable strong : L -> nat -> iProp Σ.
  Variable cleared : L -> iProp Σ.
  Variable call : C -> binding Σ (H * L) response.
  Variable name : F -> text -> iProp Σ.
  Local Notation slot := (path_slot model runtime receive absent saved strong cleared call).
  Local Notation protocol := (converter_spec model runtime receive absent saved strong cleared).
  Local Notation spec := (paths_spec args model runtime receive absent saved strong cleared call name).

  Lemma run_triple api h f encode decode p q r a b c s k :
    spec 3 api -∗ receive h (input s) -∗ name f (format s) -∗
    protocol BytesPath (call encode) -∗ protocol TextPath (call decode) -∗
    saved p a -∗ saved q b -∗ saved r c -∗ runtime (start k) None -∗
    run api (h,f,[(encode,p,a);(decode,q,b);(decode,r,c)]) (λ out,
      ⌜out = result s k⌝ ∗ receive h (input s) ∗ name f (format s) ∗
      slots slot directions [(encode,p,a);(decode,q,b);(decode,r,c)] (outputs (result s k)) ∗
      runtime (final s k) (pending (outcome (result s k)))).
  Proof.
    iIntros "#Hapi Hh Hf #He #Hd Hp Hq Hr Hw".
    iPoseProof ("Hapi" $! h f [(encode,p,a);(decode,q,b);(decode,r,c)]
      (input s) directions (limit s) (format s) (start k)
      with "[] Hh Hf [Hp Hq Hr] Hw") as "Hcall".
    { iPureIntro. split; first apply valid_format. by split. }
    { iSplitL "Hp"; first by iSplitL "".
      iSplitL "Hq"; first by iSplitL "".
      iSplitL "Hr"; first by iSplitL "". done. }
    iApply (run_wand with "Hcall"). iIntros (out) "(Hh & Hf & Hout)".
    iDestruct "Hout" as (after Hstep) "[Hslots Hw]".
    apply (exact_result s k) in Hstep as [-> ->]. by iFrame.
  Qed.
End Triple.
