From Stdlib Require Import ZArith Lia.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Conversion.
From SnakeEyes.Iris Require Import Contract Effects Keyed.
Local Open Scope Z_scope.

Section Conversion.
  Context {W O E : Type}.
  Variable model : conversion_model W O E.
  Variable maximum : Z.

  Definition valid_error w err :=
    match err with None => True | Some cls => exception_class model w cls end.
  Definition valid w (_ : O) err := valid_error w err.

  (* Clipping only applies after successful extraction. An exception
     raised by the index method survives even if it is OverflowError. *)
  Definition clipped (result : api_result Z E) :=
    match result with
    | Returned n => Returned (clip_index maximum n)
    | Raised e => Raised e
    end.

  Lemma known_clip x w result mid out after :
    (∀ r last, index_value model x w r last -> r = result ∧ last = mid) ->
    index_size model maximum x None w out after ->
    out = clipped result ∧ after = mid.
  Proof.
    intros Hknown Hstep. inversion Hstep as
      [e last Herr|n last Hn Hfit|n last _ Hn Hlarge|]; subst; last congruence.
    - destruct (Hknown _ _ Herr) as [<- <-]. done.
    - destruct (Hknown _ _ Hn) as [<- <-]. simpl. split; last done.
      f_equal. unfold clip_index. lia.
    - destruct (Hknown _ _ Hn) as [<- <-]. done.
  Qed.

  Context {Σ : gFunctors} {H I : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable error : H -> option O -> iProp Σ.
  Variable radix : I -> Z -> Prop.

  Definition conversion_spec op := unary_spec runtime receiver (convert_call model op).
  Definition base_spec (entry : binding Σ (H * I) (api_result O E)) : iProp Σ :=
    (□ ∀ p i n x w, ⌜radix i n⌝ -∗ receiver p x -∗ runtime w None -∗
      run_effect runtime entry (p,i) (base_call model x n) w (λ _ _, receiver p x))%I.
  Definition index_size_spec :=
    keyed_spec runtime receiver error valid (index_size model maximum).

  Lemma run_exact op entry p x w :
    conversion_path op (feature model w x) = AlreadyExact ->
    conversion_spec op entry -∗ receiver p x -∗ runtime w None -∗
    run entry p (λ out, ⌜out = Returned x⌝ ∗ receiver p x ∗ runtime w None)%I.
  Proof.
    intros Hroute. apply (run_unary_known runtime receiver (convert_call model op)
      entry p x w (Returned x) w).
    intros out after. by rewrite /convert_call Hroute.
  Qed.

  Lemma run_invalid_base entry p i n x w :
    radix i n -> ¬ valid_base n ->
    base_spec entry -∗ receiver p x -∗ runtime w None -∗
    run entry (p,i) (λ out, receiver p x ∗ ∃ e after,
      ⌜out = Raised e ∧ invalid_base model n w e after⌝ ∗ runtime after (Some e))%I.
  Proof.
    iIntros (Hi Hinvalid) "#Hapi Hp Hw".
    iPoseProof ("Hapi" $! p i n x w with "[//] Hp Hw") as "H".
    iApply (run_wand with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hstep) "[$ Hw]".
    inversion Hstep as [e last _ Herr| |]; subst; try contradiction. iExists e, after. by iFrame.
  Qed.

  Lemma run_clipped entry p q x w result mid :
    (∀ out after, index_value model x w out after -> out = result ∧ after = mid) ->
    index_size_spec entry -∗ receiver p x -∗ error q None -∗ runtime w None -∗
    run entry (p,q) (λ out, ⌜out = clipped result⌝ ∗ receiver p x ∗ error q None ∗
      runtime mid (pending_error result))%I.
  Proof.
    iIntros (Hknown) "Hapi Hp Hq Hw".
    iApply (run_keyed runtime receiver error valid (index_size model maximum)
      entry p q x None w _ Logic.I with "Hapi Hp Hq Hw").
    iIntros (out after Hstep) "$ $ Hw".
    destruct (known_clip _ _ _ _ _ _ Hknown Hstep) as [-> ->]. destruct result; by iFrame.
  Qed.

  Lemma run_index_error entry p q x err w e mid :
    valid_error w err ->
    (∀ out after, index_value model x w out after -> out = Raised e ∧ after = mid) ->
    index_size_spec entry -∗ receiver p x -∗ error q err -∗ runtime w None -∗
    run entry (p,q) (λ out, ⌜out = Raised e⌝ ∗ receiver p x ∗ error q err ∗ runtime mid (Some e))%I.
  Proof.
    iIntros (Hvalid Hknown) "Hapi Hp Hq Hw".
    iApply (run_keyed runtime receiver error valid (index_size model maximum)
      entry p q x err w _ Hvalid with "Hapi Hp Hq Hw").
    iIntros (out after Hstep) "$ $ Hw".
    inversion Hstep as [e' last Herr|n last Hn|n last _ Hn|n before cls err' last _ Hn]; subst.
    - destruct (Hknown _ _ Herr) as [Heq ->]. inversion Heq. by iFrame.
    - by destruct (Hknown _ _ Hn) as [Heq _].
    - by destruct (Hknown _ _ Hn) as [Heq _].
    - by destruct (Hknown _ _ Hn) as [Heq _].
  Qed.
End Conversion.
