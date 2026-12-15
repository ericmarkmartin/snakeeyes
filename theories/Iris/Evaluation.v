From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects VectorArguments Evaluation.
From SnakeEyes.Iris Require Import Contract Effects Reference ObjectCall.
Local Open Scope Z_scope.

Section Evaluation.
  Context {Σ : gFunctors} {W A O E H V Arg Ext : Type}.
  Variable m : evaluator W A O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable input : Arg -> environment O -> iProp Σ.
  Variable extended_input : Ext -> environment O -> parameters O -> iProp Σ.
  Local Notation result := (api_result O E).

  Definition eval_spec (entry : binding Σ Arg result) : iProp Σ :=
    (□ ∀ arg env w, ⌜valid m w env empty⌝ -∗ input arg env -∗ runtime w None -∗
      run_effect runtime entry arg (eval_code m env) w (λ _ _, input arg env))%I.

  Variable maximum : Z.
  Variable reference : option O -> V -> iProp Σ.

  Definition extended_spec (entry : binding Σ Ext V) : iProp Σ :=
    (□ ∀ arg env p w, ⌜valid m w env p ∧ safe_counts maximum p⌝ -∗
      extended_input arg env p -∗ runtime w None -∗
      run entry arg (λ v, extended_input arg env p ∗ ∃ out after,
        ⌜eval_extended m env p w out after⌝ ∗
        reference (encode_result id None out).1 v ∗ runtime after (pending out)))%I.

  Lemma run_no_keywords entry arg env p w :
    valid m w env p -> safe_counts maximum p -> vector_keywords (arguments p) = [] ->
    extended_spec entry -∗ extended_input arg env p -∗ runtime w None -∗
    run entry arg (λ v, extended_input arg env p ∗ ∃ (out : result) after,
      ⌜eval_extended m env p w
        (match out with Returned x => Returned (Some x) | Raised e => Raised e end) after⌝ ∗
      reference (encode_result (@Some O) None out).1 v ∗ runtime after (pending out))%I.
  Proof.
    iIntros (Hv Hcounts Hempty) "#Hapi Harg Hw".
    iPoseProof ("Hapi" with "[] Harg Hw") as "H"; first done.
    iApply (run_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as ([[x|]|e] after Hrun) "[Href Hw]".
    - iExists (Returned x), after. by iFrame.
    - exfalso. exact ((proj1 (null_without_error _ _ _ _ _ Hrun)) Hempty).
    - iExists (Raised e), after. by iFrame.
  Qed.

  Variable receiver : H -> O -> iProp Σ.
  Variable integer : V -> Z -> Prop.

  Definition frame_spec (entry : binding Σ H result) : iProp Σ :=
    (□ ∀ h f a w, ⌜may_enter m w f a 0 None⌝ -∗ receiver h f -∗ runtime w None -∗
      run_effect runtime entry h (eval_frame m a) w (λ _ _, receiver h f))%I.

  Definition frame_ex_spec (entry : binding Σ (H * V) result) : iProp Σ :=
    (□ ∀ h v f a w flag err, ⌜integer v flag ∧ may_enter m w f a flag err⌝ -∗
      receiver h f -∗ runtime w err -∗
      run_effect runtime entry (h,v) (eval_frame_ex m a flag err) w (λ _ _, receiver h f))%I.

  (* Passing zero and no exception implements the legacy frame entry. *)
  Lemma run_resume entry h zero f a w :
    integer zero 0 -> may_enter m w f a 0 None ->
    frame_ex_spec entry -∗ receiver h f -∗ runtime w None -∗
    run_effect runtime entry (h,zero) (eval_frame m a) w (λ _ _, receiver h f).
  Proof.
    iIntros (Hzero Henter) "#Hapi Hf Hw".
    iApply ("Hapi" $! h zero f a w 0 None with "[] Hf Hw"). done.
  Qed.

  Variable denotes : V -> option H -> Prop.
  Variable owns : H -> O -> iProp Σ.
  Variable exception_ref : option E -> V -> iProp Σ.
  Variable test : H -> iProp Σ.

  Definition captured arg env w v : iProp Σ :=
    (input arg env ∗ ∃ out after, ⌜eval_code m env w out after⌝ ∗
      (match out with
       | Returned x => optional_owned denotes owns (Some x) v
       | Raised e => exception_ref (Some e) v
       end) ∗ runtime after None)%I.

  Lemma run_capture (evaluate : binding Σ Arg V) take arg env w :
    valid m w env empty ->
    eval_spec (owned_binding denotes owns evaluate) -∗
    take_spec runtime exception_ref take -∗
    (□ ∀ h x, owns h x -∗ test h ∗ owns h x) -∗ input arg env -∗ runtime w None -∗
    run evaluate arg (λ v,
      (∃ h, ⌜denotes v (Some h)⌝ ∗ test h ∗ captured arg env w v) ∨
      (⌜denotes v None⌝ ∗ run take tt (captured arg env w)))%I.
  Proof.
    iIntros (Hvalid) "#Heval #Htake #Htest Harg Hw".
    iPoseProof ("Heval" with "[] Harg Hw") as "H"; first done.
    iApply (run_wand evaluate with "H"). iIntros (v) "H".
    iDestruct "H" as ([x|e]) "[Href H]"; iDestruct "H" as (after Hrun) "[Harg Hw]".
    - iDestruct "Href" as (h Hv) "Hx". iDestruct ("Htest" with "Hx") as "[Ht Hx]".
      iLeft. iExists h. iFrame "Ht". iSplit; first done. iFrame "Harg".
      iExists (Returned x), after. iFrame "Hw". iSplit; first done. iExists h. by iFrame.
    - iRight. iFrame "Href". iApply (run_wand with "(Htake Hw)").
      iIntros (r) "[Href Hw]". iFrame "Harg". iExists (Raised e), after. by iFrame.
  Qed.
End Evaluation.
