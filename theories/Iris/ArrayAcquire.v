From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed.
From SnakeEyes.Iris Require Import Contract Reference OptionalObject Publication Array.

(* With logical handles the result of promotion denotes the same
   identity as the borrow. A concrete binding with relocatable handles
   should prove its representation-specific correspondence separately. *)
Section Acquire.
  Context {Σ : gFunctors} {W O E I : Type}.
  Variable model : array_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : O -> O -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable index : I -> Z -> Prop.
  Variable live : W -> O -> Prop.
  Local Notation handle := (logical_handle hold).
  Local Notation same := (@eq (option O)).
  Local Notation address := (λ _ : W, @id O).
  Local Notation read := (read_spec model runtime receiver handle index same live address).

  Lemma acquire_read_spec family get pin :
    read family false get -∗ promote_spec runtime same handle live address pin -∗
    read family true (acquire get pin).
  Proof.
    iIntros "#Hget #Hpin !>" (p i xs x w n Hi Hxs) "Hp Hw".
    iPoseProof ("Hget" $! p i xs x w n with "[//] [//] Hp Hw") as "H".
    iApply (run_wand get with "H"). iIntros (v) "[Hp H]".
    iDestruct "H" as (out after Hread) "[[%Hv _] Hw]".
    iPoseProof ("Hpin" $! v (encode_result (@Some O) None out).1 after
      (pending_error out) with "[//] Hw") as "H".
    iApply (run_wand with "H"). iIntros (r) "[Hr Hw]".
    iFrame "Hp". iExists out, after. iFrame "Hw". iSplit; first done.
    destruct out as [y|e]; last by iDestruct "Hr" as %->.
    iDestruct "Hr" as (q ->) "[-> Hy]". iSplit.
    - iPureIntro. split; [exact (proj1 Hv)|done].
    - iExists y. by iFrame.
  Qed.
End Acquire.
