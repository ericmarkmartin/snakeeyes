From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs CharMap UTF8Roundtrip.
From SnakeEyes.Iris Require Import Contract Effects Reference ObjectCall Temporary.
Require SnakeEyes.Iris.Text SnakeEyes.Iris.Codecs SnakeEyes.Iris.CharMap.

Section Roundtrip.
  Context {Σ : gFunctors} {W O E H V N P : Type}.
  Variable model : charmap_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owns : H -> O -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable test : H -> iProp Σ.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable name : N -> option text -> iProp Σ.
  Variable errors : P -> option text -> iProp Σ.
  Let cm := codecs model.
  Let tm := strings cm.

  Definition decode_spec := unary_spec runtime receiver (from_utf8 model).

  Lemma run_default entry h n p x w :
    Iris.CharMap.adapter_spec model runtime receiver name errors FromBuffer entry -∗
    receiver h x -∗ name n None -∗ errors p None -∗ runtime w None -∗
    run entry (h,n,p) (λ out, name n None ∗ errors p None ∗
      unary_post runtime receiver (from_utf8 model) h x w out)%I.
  Proof.
    iIntros "#Hapi Hx Hn Hp Hw".
    iPoseProof ("Hapi" $! (h,n,p) (x,None,None) w with "[Hx Hn Hp] Hw") as "H"; first by iFrame.
    iApply (run_wand with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hstep) "[(Hx & $ & $) Hw]".
    iExists after. iFrame. done.
  Qed.

  Definition roundtrip_post p x s w r :=
    (receiver p x ∗ owned_post runtime denotes owns (roundtrip model release x s w) r)%I.

  (* The second call may raise. In that case the binding still has to
     release the encoded object and restore the pending exception. *)
  Lemma run_roundtrip make decode drop p x s w :
    Iris.Codecs.encoder_spec cm runtime receiver UTF8 (owned_binding denotes owns make) -∗
    decode_spec (owned_binding denotes owns decode) -∗
    release_spec runtime denotes owns release drop -∗ object_loan receiver owns test -∗
    Iris.Text.argument tm receiver p w x s -∗ runtime w None -∗
    run make p (λ v,
      (⌜denotes v None⌝ ∗ ∀ z, ⌜denotes z None⌝ -∗ roundtrip_post p x s w z) ∨
      (∃ h, ⌜denotes v (Some h)⌝ ∗ test h ∗ run decode h (λ r,
        ⌜∃ value, denotes r value⌝ ∗ run drop v (λ _, roundtrip_post p x s w r))))%I.
  Proof.
    iIntros "#Hmake #Hdecode Hdrop Hloan Hp Hw".
    iPoseProof ("Hmake" with "Hp Hw") as "H".
    iApply (run_temporary runtime receiver owns denotes test release make decode drop
      id p w (receiver p x) (encode cm UTF8 None x s) (from_utf8 model)
      (roundtrip_post p x s w) with "H Hdrop Hloan [] []").
    - iIntros (h obj mid _) "Hobj Hp Hw".
      iApply (run_wand (owned_binding denotes owns decode) with "(Hdecode Hobj Hw)").
      iIntros (out) "H". iDestruct "H" as (after Hstep) "[Hobj Hw]".
      iExists after. by iFrame.
    - iIntros (r) "Hp Hout". rewrite /roundtrip_post /roundtrip. by iFrame.
  Qed.
End Roundtrip.
