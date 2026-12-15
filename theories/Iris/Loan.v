From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Effects Methods ObjectCall Publication
  RootedOperation OperatorPhase.

Section Resolution.
  Context {Σ : gFunctors} {W E H A : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receive : H -> A -> iProp Σ.
  Variable borrow : A -> iProp Σ.

  (* A binding can decode a handle and lend resources to a logical
     operation. The restoring wand consumes exactly that loan when
     control returns, including after a callback or an exception. *)
  Definition loan_spec (resolve : binding Σ H A) : iProp Σ :=
    (□ ∀ p a w, receive p a -∗ runtime w None -∗ run resolve p (λ actual,
      ⌜actual = a⌝ ∗ borrow a ∗ (borrow a -∗ receive p a) ∗ runtime w None))%I.

  Definition loan_binding {R} (resolve : binding Σ H A) (entry : binding Σ A R)
      : binding Σ H R.
  Proof.
    refine {| run := λ p Φ, run resolve p (λ a, run entry a Φ) |}.
    iIntros (p Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (a) "H".
    by iApply (run_wand with "H Hk").
  Defined.

  Lemma implement_loan {R} resolve action (entry : binding Σ A (api_result R E)) :
    loan_spec resolve -∗ unary_spec runtime (logical_handle borrow) action entry -∗
    unary_spec runtime receive action (loan_binding resolve entry).
  Proof.
    iIntros "#Hresolve #Hentry !>" (p a w) "Hp Hw".
    iApply (run_wand resolve with "(Hresolve Hp Hw)").
    iIntros (actual) "(-> & Ha & Hclose & Hw)".
    iApply (run_unary runtime (logical_handle borrow) action entry a a w with "Hentry [Ha] Hw");
      first by iFrame.
    iIntros (out after Hstep) "[_ Ha] Hw". iExists after. iSplit; first done. iFrame. by iApply "Hclose".
  Qed.

  Context {O V Handle : Type}.
  Variable hold : O -> iProp Σ.
  Local Notation result := (api_result O E).

  Definition loan_operation (action : A -> effect W O E)
      (entry : binding Σ A result) : iProp Σ :=
    (□ ∀ arg w, borrow arg -∗ runtime w None -∗
      run_effect runtime entry arg (action arg) w
       (λ out _, borrow arg ∗ success_refs hold out))%I.

  (* The published handle can have a different representation from the
     input. Even when input and result denote the same object, publishing
     consumes the extra root and the input loan is returned separately. *)
  Lemma publish_loan resolve denotes (owns : Handle -> O -> iProp Σ)
      (publish : binding Σ result V) action entry :
    loan_spec resolve -∗ publication_spec runtime hold denotes owns publish -∗
    loan_operation action entry -∗
    unary_spec runtime receive action
      (owned_binding denotes owns (loan_binding resolve (publish_binding entry publish))).
  Proof.
    iIntros "#Hresolve #Hpub #Hentry".
    iApply (implement_loan resolve action
      (owned_binding denotes owns (publish_binding entry publish)) with "Hresolve []").
    iIntros "!>" (p a w) "[-> Ha] Hw".
    iApply (publish_run runtime hold denotes owns entry publish a (action a) w
      (λ _ _, logical_handle borrow a a) with "Hpub").
    iApply (run_effect_wand with "(Hentry Ha Hw)"). iIntros (out after _) "[Ha Ho]". by iFrame.
  Qed.
End Resolution.

Section Logical.
  Context {Σ : gFunctors} {W E O : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.

  Definition identity_binding {A} : binding Σ A A.
  Proof.
    refine {| run := λ a Φ, Φ a |}. iIntros (a Φ Ψ) "H Hk". by iApply "Hk".
  Defined.

  Lemma logical_loan :
    ⊢ loan_spec runtime (logical_handle hold) hold identity_binding.
  Proof.
    iIntros "!>" (p obj w) "[-> H] Hw". iFrame. iSplit; first done.
    iIntros "H". by iFrame.
  Qed.

  Lemma rooted_loan action entry :
    rooted_operation runtime hold action entry ⊣⊢
      loan_operation runtime hold hold action entry.
  Proof. done. Qed.
End Logical.


Section MoreInputs.
  Context {Σ : gFunctors} {W E H K A B : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receive : H -> A -> iProp Σ.
  Variable borrow : A -> iProp Σ.
  Variable receive_right : K -> B -> iProp Σ.
  Variable borrow_right : B -> iProp Σ.

  Definition pair_resources (p : H * K) (args : A * B) : iProp Σ :=
    (receive p.1 args.1 ∗ receive_right p.2 args.2)%I.

  Definition pair_loan (args : A * B) : iProp Σ := (borrow args.1 ∗ borrow_right args.2)%I.

  Definition pair_binding (left : binding Σ H A) (right : binding Σ K B)
      : binding Σ (H * K) (A * B).
  Proof.
    refine {| run := λ p Φ, run left p.1 (λ a, run right p.2 (λ b, Φ (a,b))) |}.
    iIntros (p Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (a) "H".
    iApply (run_wand with "H"). iIntros (b) "H". by iApply "Hk".
  Defined.

  Lemma loan_pair left right :
    loan_spec runtime receive borrow left -∗ loan_spec runtime receive_right borrow_right right -∗
    loan_spec runtime pair_resources pair_loan (pair_binding left right).
  Proof.
    iIntros "#Hl #Hr !>" ([p q] [a b] w) "[Hp Hq] Hw".
    iApply (run_wand left with "(Hl Hp Hw)"). iIntros (x) "(-> & Ha & Hleft & Hw)".
    iApply (run_wand right with "(Hr Hq Hw)"). iIntros (y) "(-> & Hb & Hright & Hw)".
    rewrite /pair_loan /=. iFrame. iSplit; first done.
    iIntros "[Ha Hb]". iSplitL "Hleft Ha"; [by iApply "Hleft"|by iApply "Hright"].
  Qed.

  Variable missing : H -> iProp Σ.
  Definition nullable (p : H) (obj : option A) : iProp Σ :=
    match obj with Some a => receive p a | None => missing p end.

  Definition null_test (check : binding Σ H bool) : iProp Σ :=
    (□ ∀ p obj w, nullable p obj -∗ runtime w None -∗ run check p (λ absent,
       ⌜absent = match obj with Some _ => false | None => true end⌝ ∗
       nullable p obj ∗ runtime w None))%I.

  Definition nullable_binding (check : binding Σ H bool) (decode : binding Σ H A)
      : binding Σ H (option A).
  Proof.
    refine {| run := λ p Φ, run check p (λ absent, if absent then Φ None
      else run decode p (λ obj, Φ (Some obj))) |}.
    iIntros (p Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros ([]) "H"; first by iApply "Hk".
    iApply (run_wand with "H"). iIntros (obj) "H". by iApply "Hk".
  Defined.

  Lemma loan_nullable check decode :
    null_test check -∗ loan_spec runtime receive borrow decode -∗
    loan_spec runtime nullable (accepted_ref borrow) (nullable_binding check decode).
  Proof.
    iIntros "#Htest #Hdecode !>" (p obj w) "Hp Hw".
    iApply (run_wand check with "(Htest Hp Hw)"). iIntros (flag) "(-> & Hp & Hw)".
    destruct obj as [a|].
    - iApply (run_wand decode with "(Hdecode Hp Hw)"). iIntros (x) "(-> & Ha & Hclose & Hw)".
      by iFrame.
    - iFrame "Hw". iSplit; first done. by iIntros "_".
  Qed.
End MoreInputs.
