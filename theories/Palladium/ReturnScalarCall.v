From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Length.
From SnakeEyes.Iris Require Import Contract Ownership Size.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing
  CallbackRefinement ReturnObject ReturnResources ReturnTyping ReturnCalls.

Section Length.
  Context {W Id Slot F : Type}.
  Variable m : runtime_model W Id Slot F.

  (* A measurement can mutate the original world or raise. Dispatch
     requires an empty return channel and leaves it empty on either
     exit, even when a user method implements the slot. *)
  Theorem before_length x s out t :
    size_action (return_model m) x s out t <->
    before_return (size_action m) x s out t.
  Proof.
    split.
    - intros [e after Hmissing [Hs [Herror Ht]]|k r after Hslot [Hs [Hcall Ht]]].
      + split; first done. split; last done. by eapply Missing.
      + split; first done. split; last done. by eapply Dispatch.
    - intros [Hs [Hstep Ht]]. inversion Hstep; subst.
      + by eapply Missing.
      + by eapply Dispatch.
  Qed.

  Lemma before_length_refines :
    implements_action (before_return (size_action m)) (size_action (return_model m)).
  Proof.
    intros x s (out & t & Hstep). split.
    - exists out, t. by apply before_length.
    - intros r after. apply before_length.
  Qed.

  Context `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (machine_state W Id),
    !ghost_varG Σ (machine_state (result_world W Id) Id)}.
  Variable γ : object_names.
  Variable δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation check := (object_typed m γ δ heap extra).
  Local Notation env := (environment Σ W Id).
  Local Notation open_frame := (channel_context None).

  Lemma return_bind_length (Γ : env) (D : Z -> env) (P : Z -> Prop) zs i x next Q :
    names Γ !! i = Some x ->
    (∀ token, operation_typed γ token heap extra (size_action m) Γ x
      (bind_post m D P (on_raise Q))) ->
    (∀ z, P z -> names (D z) = names Γ) ->
    (∀ z, P z -> check (D z) (z::zs) next Q) ->
    check Γ zs (BindLength i next) Q.
  Proof.
    intros Hi Hread Hnames Hnext.
    have Hne : Γ ≠ [] by intros ->; rewrite /names /= lookup_nil in Hi.
    eapply TyBindLength with (x := x) (D := λ z, open_frame (D z)) (P := P);
      [by rewrite channel_names| | |exact Hnext].
    - eapply operation_refines; first exact before_length_refines.
      eapply lift_operation; [exact Hne|exact Hread|].
      iIntros (w [n|e]) "H".
      + iDestruct "H" as "[%Hz Henv]". iSplit; first done.
        have Hnonempty : D (length_Z n) ≠ [].
        { intros Hbad. have Hsame := Hnames _ Hz. rewrite -Hsame Hbad /names /= lookup_nil in Hi.
          discriminate. }
        rewrite channel_evidence //. by iFrame.
      + iExists (Raised e). by iFrame.
    - intros z Hz. rewrite !channel_names. by apply Hnames.
  Qed.
End Length.
