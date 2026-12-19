From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Interop.
From SnakeEyes.Iris Require Import Contract Effects Methods ItemCalls Interop.
From SnakeEyes.Palladium Require Import Named Expression ExpressionFrame FramePositional.

(* For a tail call whose operands are all local reads, each caller
   loan can serve at most one input to the callee. Unused occurrences
   stay in the suspended caller, even if their identities are never
   read by either body. *)
Module PositionalLoans.
  Section Names.
    Context `{EqDecision Name} {Id : Type}.
    Variable params : list Name.
    Variable xs : list Id.
    Local Notation locals := (zip params (body_inputs xs)).

    Lemma fetched name x :
      fetch name locals = Some (ObjectValue x) -> (name,x) ∈ zip params xs.
    Proof.
      induction params as [|p rest IH] in xs |- *; first done.
      destruct xs as [|v more]; first done.
      cbn [fetch body_inputs fmap list_fmap zip zip_with].
      case_decide as Hname; rewrite elem_of_cons.
      - intros [= <-]. left. by subst p.
      - intros Hfetch. right. by apply IH.
    Qed.

    Lemma arguments names values :
      length xs = length params ->
      supplied locals names values ->
      NoDup names -> values ⊆+ xs.
    Proof.
      intros Hlen Hargs Hnames.
      have Heq := Forall2_length _ _ _ Hargs.
      have Hin : ∀ a, a ∈ zip names values -> a ∈ zip params xs.
      { clear Hnames Heq. induction Hargs as [|n v ns vs Hlookup _ IH].
        - by intros a; rewrite elem_of_nil.
        - intros a. rewrite /= elem_of_cons. intros [->|Hin]; last by apply IH.
          by apply fetched. }
      have Hzip : zip names values ⊆+ zip params xs.
      { apply NoDup_submseteq; last done. apply (NoDup_fmap_1 fst).
        by rewrite fst_zip; last by rewrite Heq. }
      have Hids := fmap_submseteq snd _ _ Hzip.
      by rewrite !snd_zip in Hids; [|rewrite Hlen|rewrite Heq].
    Qed.
  End Names.

  Section Binding.
    Context {Σ : gFunctors} {W Id : Type}.
    Variable api : expression_runtime W Id.
    Variable runtime : W -> option Id -> iProp Σ.
    Variable hold : Id -> iProp Σ.
    Variable invoke : binding Σ (Id * list Id) (api_result Id Id).
    Local Notation refs := (positional_refs hold).
    Local Notation service := (item_call_spec runtime hold refs hold (call_object api) invoke).

    Lemma run_borrowed f values xs w :
      f :: values ⊆+ xs ->
      service -∗ refs xs -∗ runtime w None -∗
      run_effect runtime invoke (f,values) (call_object api f values) w
        (λ out _, refs xs ∗ success_refs hold out).
    Proof.
      intros [unused Hperm]%submseteq_Permutation.
      have Hsplit : refs xs ⊣⊢ hold f ∗ refs values ∗ refs unused.
      { by rewrite /positional_refs Hperm /= big_sepL_app. }
      iIntros "#H Hxs Hw". iEval (rewrite Hsplit) in "Hxs".
      iDestruct "Hxs" as "(Hf & Hargs & Hrest)".
      iApply (run_effect_wand with "(H Hf Hargs Hw)").
      iIntros (out after _) "(Hf & Hargs & Ho)". rewrite Hsplit. by iFrame.
    Qed.

    Context `{EqDecision Name}.
    Variable code : Id.
    Variable params : list Name.
    Variable fn : Name.
    Variable args : list Name.
    Local Notation body := (positional_body code params fn args).

    Lemma forward_inputs instructions f values xs w :
      lower_frame body xs = Some instructions ->
      fetch fn (body_locals body xs) = Some (ObjectValue f) ->
      supplied (body_locals body xs) args values ->
      NoDup (fn :: args) ->
      service -∗ refs xs -∗ runtime w None -∗
      run_effect runtime invoke (f,values) (frame_execution body api xs) w
        (λ out _, refs xs ∗ success_refs hold out).
    Proof.
      intros Hlower Hf Hargs Hnames.
      destruct (lower_frame_valid _ _ _ Hlower) as (_ & Hlen & _).
      have Hloans : f :: values ⊆+ xs.
      { apply (arguments params xs (fn :: args) _ Hlen); last done. by constructor. }
      iIntros "#H Hxs Hw".
      iPoseProof (run_borrowed _ _ _ w Hloans with "H Hxs Hw") as "Hrun".
      iApply (run_wand invoke with "Hrun"). iIntros (out) "Hout".
      iDestruct "Hout" as (t Hstep) "[Hrefs Hw]". iExists t. iFrame.
      iPureIntro. by apply (positional_execution api _ _ _ _ _ _ _ _ _ _ _ Hlower Hf Hargs).
    Qed.
    (* The frame's code identity has its own loan. Even a callback
       that swaps the callable's code cannot retire this active one. *)
    Theorem execute instructions f values xs w :
      lower_frame body xs = Some instructions ->
      fetch fn (body_locals body xs) = Some (ObjectValue f) ->
      supplied (body_locals body xs) args values ->
      NoDup (fn :: args) ->
      service -∗ hold code -∗ refs xs -∗ runtime w None -∗
      run_effect runtime invoke (f,values) (frame_execution body api xs) w
        (λ out _, hold code ∗ refs xs ∗ success_refs hold out).
    Proof.
      iIntros (Hlower Hf Hargs Hnames) "#H Hcode Hxs Hw".
      iApply (run_effect_frame with "Hcode").
      by iApply (forward_inputs instructions _ _ _ _ Hlower Hf Hargs Hnames
        with "H Hxs Hw").
    Qed.
  End Binding.
End PositionalLoans.
