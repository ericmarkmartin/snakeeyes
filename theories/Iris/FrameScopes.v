From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Traceback FrameScopes.
From SnakeEyes.Iris Require Import Contract Reference Traceback.

Section Scopes.
  Context {Σ : gFunctors} {W A O E V H : Type}.
  Variable m : scopes W A O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable live : W -> O -> Prop.
  Variable handle : W -> O -> H.
  Variable owned : H -> O -> iProp Σ.
  Local Notation borrow := (current_borrow denotes live handle).
  Local Notation strong := (optional_owned denotes owned).

  Definition reference mode w obj v : iProp Σ :=
    match mode with Borrow => ⌜borrow w obj v⌝%I | Strong => strong obj v end.

  (* Builtins and globals borrow or acquire the same mapping. Both
     forms preserve the indicator even on a missing globals result. *)
  Definition namespace_spec key mode (entry : binding Σ unit V) : iProp Σ :=
    (□ ∀ w err, runtime w err -∗
      run entry tt (λ v, reference mode w (lookup m key w) v ∗ runtime w err))%I.

  Definition get_frame_spec (entry : binding Σ unit V) : iProp Σ :=
    (□ ∀ w, runtime w None -∗ run entry tt (λ v,
      ∃ obj after, ⌜get_frame m w obj after⌝ ∗
        ⌜borrow after obj v⌝ ∗ runtime after None))%I.

  Definition locals_spec mode (entry : binding Σ unit V) : iProp Σ :=
    (□ ∀ w, runtime w None -∗ run entry tt (λ v,
      ∃ out after, ⌜get_locals m mode w out after⌝ ∗
        reference mode after (encode_result (@Some O) None out).1 v ∗
        runtime after (pending out)))%I.

  Lemma run_direct_locals mode entry w a obj :
    current m w = Some a -> indirect m w a = false ->
    stored m DirectLocals w a = Some obj -> is_proxy m w obj = false ->
    locals_spec mode entry -∗ runtime w None -∗
    run entry tt (λ v, ∃ after,
      ⌜match mode with Borrow => release m obj None w after | Strong => after = w end⌝ ∗
      reference mode after (Some obj) v ∗ runtime after None)%I.
  Proof.
    iIntros (Ha Hdirect Hstored Hplain) "#Hget Hw".
    iApply (run_wand with "(Hget Hw)"). iIntros (v) "H".
    iDestruct "H" as (out after Hget) "[Href Hw]".
    destruct (direct_locals _ _ _ _ _ _ _ Ha Hdirect Hstored Hplain Hget) as [-> Hafter].
    iExists after. by iFrame.
  Qed.

  (* The frame loan is scoped to the read. Its tokens can be taken
     out of the runtime for this call and must be returned together. *)
  Variable test : H -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable loaned : W -> option E -> iProp Σ.

  Definition frame_loan : iProp Σ :=
    (□ ∀ w f a, ⌜live w f ∧ current m w = Some a ∧ visible m w a = Some f⌝ -∗
      runtime w None -∗ test (handle w f) ∗ receiver (handle w f) f ∗ loaned w None ∗
      (receiver (handle w f) f -∗ loaned w None -∗ runtime w None))%I.

  Definition code_result w v : iProp Σ :=
    (∃ obj after, ⌜get_frame m w obj after⌝ ∗
      strong (current_code m w obj) v ∗ runtime after None)%I.

  Lemma run_current_code get read w :
    get_frame_spec get -∗
    code_spec (traces m) loaned receiver strong read -∗
    frame_loan -∗ runtime w None -∗
    run get tt (λ v,
      (⌜denotes v None⌝ ∗ ∀ null, ⌜denotes null None⌝ -∗ code_result w null) ∨
      (∃ h, ⌜denotes v (Some h)⌝ ∗ test h ∗ run read h (code_result w)))%I.
  Proof.
    iIntros "#Hget #Hread #Hloan Hw".
    iApply (run_wand with "(Hget Hw)"). iIntros (v) "H".
    iDestruct "H" as ([f|] after Hframe Hv) "Hw".
    - destruct (get_frame_info _ _ _ _ Hframe) as (a & Ha & Hafter & Hvisible & Hinfo).
      destruct Hv as [Hlive Hv]. iRight. iExists (handle after f). iSplit; first done.
      iDestruct ("Hloan" $! after f a with "[] Hw") as "($ & Hf & Hw & Hback)"; first done.
      iPoseProof ("Hread" $! _ f (info m w a) after None with "[] Hf Hw") as "H"; first done.
      iApply (run_wand with "H"). iIntros (r) "(Hf & Href & Hw)".
      iExists (Some f), after. iSplit; first done. rewrite /current_code Ha /=.
      iFrame "Href". by iApply ("Hback" with "Hf Hw").
    - iLeft. iSplit; first done. iIntros (null Hnull). iExists None, after. by iFrame.
  Qed.

  Lemma code_already_visible w a f v :
    current m w = Some a -> visible m w a = Some f ->
    code_result w v -∗ strong (Some (code (info m w a))) v ∗ runtime w None.
  Proof.
    iIntros (Ha Hf) "H". iDestruct "H" as (obj after Hframe) "[Href Hw]".
    destruct (already_visible _ _ _ _ _ _ Ha Hf Hframe) as [-> ->].
    rewrite /current_code Ha /=. by iFrame.
  Qed.
End Scopes.
