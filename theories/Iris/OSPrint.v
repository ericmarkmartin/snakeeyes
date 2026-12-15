From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Text StringFormat OSPrint.
From SnakeEyes.Iris Require Import Contract.

Section Print.
  Context {Σ : gFunctors} {W D N P A : Type}.
  Variable platform : formatter W.
  Variable state : W -> iProp Σ.
  Variable size : N -> Z -> Prop.
  Variable space : D -> nat -> iProp Σ.
  Variable stored : D -> nat -> text -> iProp Σ.
  Variable source : P -> text -> iProp Σ.
  Variable before : A -> P -> iProp Σ.
  Variable spent : A -> iProp Σ.

  (* The opaque cursor and the string it denotes are separate. A direct
     variadic import instantiates the cursor with the unit type. *)
  Definition post dst capacity p q args fmt pat value w code : iProp Σ :=
    (source p fmt ∗ source q value ∗ spent args ∗ ∃ contents after,
      ⌜printed platform capacity pat value w code contents after⌝ ∗
      stored dst capacity contents ∗ state after)%I.

  Definition spec (entry : binding Σ (D * N * P * P * A) Z) : iProp Σ :=
    (□ ∀ dst count p q args capacity fmt pat value w,
      ⌜size count (Z.of_nat (S capacity)) ∧ permitted capacity ∧ parse fmt = Some pat⌝ -∗
      space dst capacity -∗ source p fmt -∗ source q value -∗ before args q -∗ state w -∗
      run entry (dst,count,p,q,args) (post dst capacity p q args fmt pat value w))%I.

  Lemma run_single_byte entry dst one p q args fmt pat value w :
    size one 1%Z -> parse fmt = Some pat ->
    spec entry -∗ space dst 0 -∗ source p fmt -∗ source q value -∗
    before args q -∗ state w -∗
    run entry (dst,one,p,q,args) (λ code,
      source p fmt ∗ source q value ∗ spent args ∗ stored dst 0 [] ∗
      ∃ after, ⌜printed platform 0 pat value w code [] after⌝ ∗ state after)%I.
  Proof.
    iIntros (Hone Hfmt) "#Hapi Hspace Hp Hq Hargs Hw".
    iPoseProof ("Hapi" $! dst one p q args 0 fmt pat value w
      with "[] Hspace Hp Hq Hargs Hw") as "H".
    { iPureIntro. split; [done|]. split; [done|done]. }
    iApply (run_wand with "H"). iIntros (code) "($ & $ & $ & H)".
    iDestruct "H" as (contents after Hout) "[Hstored Hafter]".
    have Hnil := no_payload _ _ _ _ _ _ _ Hout. subst contents. by iFrame.
  Qed.
End Print.
