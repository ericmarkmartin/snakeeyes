From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Integral Length Boxing.
From SnakeEyes.Iris Require Import Contract Effects ObjectCall Methods Adoption
  Argument Capture Integral.

Section Boxing.
  Context {Σ : gFunctors} {W Id E : Type}.
  Variable model : integral_model W Id E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Local Notation result := (api_result Id E).
  Context {max : Z}.

  Definition box_spec (entry : binding Σ (length_value max) result) :=
    (□ ∀ n w, runtime w None -∗
      run_effect runtime entry n (box_length model n) w (λ out _, success_refs hold out))%I.

  Context {A : Type}.
  Variable receiver : A -> Id -> iProp Σ.
  Variable size : Id -> effect W (length_value max) E.

  Definition boxed_size_spec (entry : binding Σ A result) :=
    (□ ∀ p obj w, receiver p obj -∗ runtime w None -∗
      run_effect runtime entry p (boxed_size model size obj) w
        (λ out _, receiver p obj ∗ success_refs hold out))%I.

  (* A scalar size binding is still independently usable. Receiving an
     object adds exactly one owned result, even if it is the receiver. *)
  Lemma from_size measure make :
    unary_spec runtime receiver size measure -∗ box_spec make -∗
    boxed_size_spec (chain_binding measure make).
  Proof.
    iIntros "#Hsize #Hmake !>" (p obj w) "Hp Hw".
    iApply (run_chain runtime measure make p (size obj) (box_length model) w
      (λ _ _, receiver p obj) with "(Hsize Hp Hw) []").
    - by iIntros (e after _) "$".
    - iIntros (n mid _) "Hp Hw".
      by iApply (run_effect_frame with "Hp (Hmake Hw)").
  Qed.

  Theorem run_boxed_size entry p obj w :
    boxed_size_spec entry -∗ receiver p obj -∗ runtime w None -∗
    run entry p (λ out, ∃ after,
      ⌜boxed_size model size obj w out after⌝ ∗ receiver p obj ∗
      runtime after (pending out) ∗
      match out with
      | Returned x => hold x ∗ ⌜exact_integer model after x /\
          exists z, (0 <= z <= max)%Z /\ integer_payload model after x = Some z⌝
      | Raised _ => emp
      end)%I.
  Proof.
    iIntros "#H Hp Hw". iApply (run_wand with "(H Hp Hw)").
    iIntros (out) "Hout". iDestruct "Hout" as (after Hstep) "[[Hp Hx] Hw]".
    iExists after. iFrame "Hp Hw". iSplit; first done.
    destruct out as [x|e]; last done. iFrame "Hx". iPureIntro.
    eapply boxed_size_result; eassumption.
  Qed.
End Boxing.

Section Constructor.
  Context {Σ : gFunctors} {W Id E H I V : Type} {max : Z}.
  Variable model : integral_model W Id E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable owns : H -> Id -> iProp Σ.
  Variable scalar : I -> Z -> Prop.
  Variable encode : length_value max -> I.

  (* Capture the very reference produced by the integer API. No extra
     allocation or identity choice is introduced by the binding. *)
  Theorem from_make_int (entry : binding Σ I V) :
    (forall n, scalar (encode n) (length_Z n)) ->
    construct_spec model runtime scalar MakeInt (owned_binding denotes owns entry) -∗
    box_spec model runtime (held denotes owns)
      (reindex_binding (capture runtime denotes owns entry) encode).
  Proof.
    iIntros (Hencode) "#H". iIntros "!>" (n w) "Hw".
    iPoseProof ("H" $! (encode n) (length_Z n) w with "[%] Hw") as "Hr"; first by apply Hencode.
    iPoseProof (run_capture with "Hr") as "Hr".
    iApply (run_effect_wand with "Hr"). by iIntros (out after _) "[_ $]".
  Qed.
End Constructor.
