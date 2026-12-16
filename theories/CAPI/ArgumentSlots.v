From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result ParseArgs ArgumentSlots.
From SnakeEyes.Iris Require Import ParseArgs ArgumentSlots.
From SnakeEyes.CAPI Require Import ParseArgs.

(* At the C boundary old words are arbitrary pointer-sized values.
   This view includes stale addresses and uninitialized contents. *)
Definition encode {O} (address : O -> loc) x := val_of_loc (address x).

Lemma patch_words {O} (address : O -> loc) old changes :
  apply_writes address old changes = patch (encode address) old changes.
Proof.
  revert old. induction changes as [|[x|] rest IH]; intros [|v vs]; simpl; try done.
  all: f_equal; apply IH.
Qed.

Lemma patch_handles {O} (address : O -> loc) (null : val) old changes :
  let word := λ h, match h with Some x => val_of_loc (address x) | None => null end in
  apply_writes address (word <$> old) changes = word <$> patch Some old changes.
Proof. simpl. rewrite patch_words map_patch. done. Qed.

Section View.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.
  Definition ready w x := live w x /\ (address w x).2 <> 0.

  Lemma slots_equiv w ps old (out : report O E) after :
    result_slots (storage live address) w ps old out after ⊣⊢
      ⌜(length (writes out) <= length ps)%nat⌝ ∗
      Iris.ArgumentSlots.cells cell ps (patch (encode (address w)) old (writes out)) ∗
      ⌜match status out with
       | Returned _ => Forall (ready after) (omap id (writes out))
       | Raised _ => True
       end⌝.
  Proof. rewrite /result_slots /storage /= patch_words. done. Qed.

  Lemma retained_prefix w ps old xs :
    (length xs <= length old)%nat ->
    result_slots (storage live address) w ps old (accepted (E:=E) xs) w -∗
    cells ps ((encode (address w) <$> xs) ++ drop (length xs) old) ∗
    ⌜Forall (ready w) xs⌝.
  Proof.
    intros Hle. rewrite slots_equiv /accepted /=.
    iIntros "(_ & H & %Hlive)". rewrite -patch_prefix; last done.
    iFrame "H". iPureIntro.
    by rewrite written_objects in Hlive.
  Qed.
End View.
