From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Length.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language Resources Typing Refinement FrameFacts LengthFusion.

(* Place an arbitrary assertion with one existing local. The remaining
   locals still carry their roots but need no additional permission. *)
Section Carry.
  Context {Σ : gFunctors} {W Id : Type}.
  Definition carry_evidence (xs : list Id) (P : W -> iProp Σ) : environment Σ W Id :=
    match xs with [] => [] | x :: ys => (x,λ w _, P w) :: receiver_env ys [] end.

  Variable xs : list Id.
  Variable P : W -> iProp Σ.
  Lemma carry_names : names (carry_evidence xs P) = xs.
  Proof. destruct xs; first done. rewrite /carry_evidence /= receiver_names. by rewrite app_nil_r. Qed.

  Lemma carry_exact w : xs ≠ [] -> evidence (carry_evidence xs P) w ⊣⊢ P w.
  Proof.
    destruct xs as [|x ys]; first done. intros _.
    rewrite /carry_evidence /evidence big_sepL_cons.
    change (P w ∗ evidence (receiver_env ys []) w ⊣⊢ P w).
    by rewrite receiver_evidence /evidence big_sepL_nil right_id.
  Qed.
End Carry.

Section Typing.
  Context {W Slot F : Type} `{Countable Id, !objectsG Σ Id,
    !ghost_varG Σ (machine_state W Id)}.
  Variable m : runtime_model W Id Slot F.
  Variable γ : object_names.
  Variable δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation typed := (typed_regs m γ δ heap extra).
  Implicit Types (Γ : environment Σ W Id) (Q : postcondition Σ W Id).

  Lemma return_scalar_zero Γ z zs Q :
    typed Γ (z :: zs) (ReturnScalar 0) Q ->
    ∀ w, evidence Γ w ⊢ Q w (Returned z).
  Proof.
    intros Htyped. remember (ReturnScalar (F := F) 0) as body eqn:Hbody.
    remember (z :: zs) as stack eqn:Hstack. induction Htyped; try discriminate.
    - injection Hbody as ->. subst. simpl in *.
      lazymatch goal with
      | H : Some _ = Some _ |- _ => injection H as Heq; subst
      end.
      iIntros (w) "HE". by iApply H1.
    - iIntros (w) "HE".
      iDestruct (H2 w with "HE") as "[[%Ha HL]|[%Hb HR]]".
      + by iApply (H4 Ha Hbody Hstack w).
      + by iApply (H6 Hb Hbody Hstack w).
  Qed.

  (* The same postcondition can include linear resources delivered
     after an arbitrary effectful length method. The extra scalar
     instruction just carries those resources to the exit. *)
  Theorem return_length_typing Γ zs i Q :
    typed Γ zs (ReturnLength i) Q <-> typed Γ zs (save_and_return i) Q.
  Proof.
    split.
    - intros Hdirect. remember (ReturnLength (F := F) i) as body eqn:Hbody.
      induction Hdirect; try discriminate.
      + injection Hbody as <-.
        have Hne : names Γ ≠ [] by intros He; rewrite He lookup_nil in H0.
        eapply TyBindLength with
          (D := λ z, carry_evidence (names Γ) (λ w, Q w (Returned z))) (P := λ _, True)
          (x := x); first done.
        * eapply operation_consequence; [eassumption|apply entails_refl|].
          intros w [n|e]; last done. rewrite /bind_post carry_exact //.
          by iIntros "$".
        * intros z _. apply carry_names.
        * intros z _. eapply TyReturnScalar with (z := z); first done.
          intros w. rewrite carry_exact //. by iIntros "$".
      + eapply TyCases; [exact H0|exact H1|exact H2|auto|auto].
    - unfold save_and_return. intros Hbound.
      remember (BindLength (F := F) i (ReturnScalar 0)) as body eqn:Hbody.
      induction Hbound; try discriminate.
      + injection Hbody as <- ->.
        eapply TyLength with (x := x); first done.
        eapply operation_consequence; [eassumption|apply entails_refl|].
        intros w [n|e]; last done. rewrite /bind_post /length_post.
        iIntros "[%Hz Henv]".
        lazymatch goal with
        | Hnext : ∀ z, _ -> typed _ _ (ReturnScalar 0) _ |- _ =>
          by iApply (return_scalar_zero _ _ _ _ (Hnext _ Hz) w with "Henv")
        end.
      + eapply TyCases; [exact H0|exact H1|exact H2|auto|auto].
  Qed.
End Typing.
