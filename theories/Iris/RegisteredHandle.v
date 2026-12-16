From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram Objects CacheProgram
  Ledger CacheLedger.
From SnakeEyes.Iris Require Import Contract Reference ObjectCall Methods Publication LoanFrame
  Ownership CountedTransition RegisteredReply RegisteredResult PrivateReply Realization.

(* A client can make calls through published handles. Keep the raw
   handle result accessible to clients while accounting privately for
   its reference and for any pending exception. *)
Section Handles.
  Context {S A H : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable pool : object_heap Id.
  Variable η : gname.
  Variable pin : iProp Σ.
  Variable arg : H -> A -> iProp Σ.
  Variable step : A -> effect S Id Id.
  Variable action : A -> effect (world S Id) Id Id.
  Local Notation state := (counted γ pool η).
  Local Notation current := (reserved pin (registered γ pool η)).
  Local Notation public := (reserved pin (private_roots γ pool η)).
  Hypothesis accounting : ∀ a,tracks ∅ (issued_roots Some) (step a) (action a).

  Section Raw.
    Context {K V : Type}.
    Variable denotes : V -> option K -> Prop.
    Variable owns : K -> Id -> iProp Σ.
    Variable call : binding Σ H V.
    Local Notation entry := (owned_binding denotes owns call).

    Lemma run_call h a s rs :
      unary_spec current arg action entry -∗
      arg h a -∗ pin -∗ state s rs None -∗
      run call h (λ v, arg h a ∗ pin ∗ ∃ out t,⌜step a s out t⌝ ∗
        result_reference denotes owns out v ∗ state t (register rs (issued Some out)) (pending out)).
    Proof.
      rewrite owned_call_equiv. iIntros "#Hop Ha Hpin Hw".
      iPoseProof ("Hop" $! h a (s,rs) with "Ha [Hpin Hw]") as "Hrun"; first by iFrame.
      iApply (run_wand call with "Hrun"). iIntros (v) "[$ Hout]".
      iDestruct "Hout" as (out [t ts] Hcount) "H".
      iEval (rewrite -result_reference_equiv) in "H".
      iDestruct "H" as "[Href [$ Hw]]".
      have Hstep := accounting a s rs out t ts.
      rewrite right_id frame_register in Hstep. apply Hstep in Hcount as [Hcall ->].
      iExists out,t. by iFrame.
    Qed.

    Lemma hide :
      unary_spec current arg action entry -∗ unary_spec public arg step entry.
    Proof.
      iIntros "#Hop". rewrite owned_call_equiv.
      iIntros "!>" (h a s) "Ha [Hpin Hw]". iDestruct "Hw" as (rs) "Hw".
      iPoseProof (run_call h a s rs with "Hop Ha Hpin Hw") as "Hrun".
      iApply (run_wand call with "Hrun").
      iIntros (v) "($ & Hpin & H)".
      iDestruct "H" as (out t Hstep) "[Href Hw]". iExists out,t.
      rewrite -result_reference_equiv. by iFrame.
    Qed.
  End Raw.

  Variable call : binding Σ H (option Id).
  Local Notation hold := (root γ).
  Local Notation denotes := (@eq (option Id)).
  Local Notation own := (logical_handle hold).
  Local Notation entry := (owned_binding denotes own call).

  Theorem run_exact h a code s rs out t :
    implements (step a) code -> code s = (out,t) ->
    unary_spec current arg action entry -∗
    arg h a -∗ pin -∗ state s rs None -∗
    run call h (λ v,⌜v = (encode_result Some None out).1⌝ ∗
      arg h a ∗ pin ∗ returned γ pool η rs out t)%I.
  Proof.
    iIntros (Hcode Hanswer) "H Ha Hpin Hw".
    iPoseProof (run_call denotes own call h a s rs with "H Ha Hpin Hw") as "H".
    iApply (run_wand call with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (r u Hstep) "[Href Hw]".
    apply Hcode in Hstep. rewrite Hanswer in Hstep. destruct Hstep as [-> ->].
    destruct out as [x|err].
    - iDestruct "Href" as (obj ->) "[-> Hx]". by iFrame.
    - iDestruct "Href" as %->. by iFrame.
  Qed.

  Corollary execute h a code s rs out t :
    realizable call -> implements (step a) code -> code s = (out,t) ->
    unary_spec current arg action entry -∗
    arg h a -∗ pin -∗ state s rs None ==∗
    arg h a ∗ pin ∗ returned γ pool η rs out t.
  Proof.
    iIntros (Hreal Hcode Hanswer) "H Ha Hpin Hw".
    iPoseProof (run_exact h a code s rs out t Hcode Hanswer with "H Ha Hpin Hw") as "H".
    iMod (Hreal h _ with "H") as (v) "[_ $]". done.
  Qed.
End Handles.
