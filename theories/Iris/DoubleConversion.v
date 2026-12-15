From Stdlib Require Import ZArith List.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text DoubleText DoubleConversion.
From SnakeEyes.Iris Require Import Contract.

Section Conversion.
  Context {Σ : gFunctors} {W O E D : Type}.
  Variable m : conversion W O E D.
  Variable runtime : W -> option E -> iProp Σ.
  Variable errno : Z -> iProp Σ.

  Section Reading.
    Context {P A H : Type}.
    Variable read : P -> text -> iProp Σ.
    Variable slot : A -> iProp Σ.
    Variable written : A -> P -> nat -> iProp Σ.
    Variable live : H -> option O -> iProp Σ.

    Definition parse_spec (entry : binding Σ (P * option A * H) (api_result D E)) : iProp Σ :=
      (□ ∀ p a h input exc old w, ⌜valid_exception m w exc⌝ -∗
        read p input -∗ (match a with None => emp | Some addr => slot addr end) -∗
        live h exc -∗ errno old -∗ runtime w None -∗
        run entry (p,a,h) (λ out, ∃ pos final after,
          ⌜parse m (match a with Some _ => true | None => false end) exc input w out pos after⌝ ∗
          read p input ∗ (match a with None => emp | Some addr => written addr p pos end) ∗
          live h exc ∗ errno final ∗ runtime after (pending out)))%I.

    Lemma run_cursor entry p a h input old w :
      parse_spec entry -∗ read p input -∗ slot a -∗ live h None -∗ errno old -∗ runtime w None -∗
      run entry (p,Some a,h) (λ out, ∃ pos final after,
        ⌜parse m true None input w out pos after ∧ (pos <= length input)%nat⌝ ∗
        read p input ∗ written a p pos ∗ live h None ∗ errno final ∗ runtime after (pending out))%I.
    Proof.
      iIntros "#Hapi Hp Ha Hh Herr Hw".
      iPoseProof ("Hapi" $! p (Some a) h input None old w
        with "[] Hp Ha Hh Herr Hw") as "H"; first done.
      iApply (run_wand with "H"). iIntros (out) "H".
      iDestruct "H" as (pos final after Hparse) "H".
      iExists pos, final, after. iFrame. iPureIntro.
      split; [assumption|by eapply end_in_bounds].
    Qed.
  End Reading.

  Section Printing.
    Context {U V A S R : Type}.
    Variable represents : U -> D -> Prop.
    Variable arguments : V -> request -> Prop.
    Variable slot : A -> S -> option Z -> iProp Σ.
    Variable output : R -> option text -> iProp Σ.

    Definition format_spec (entry : binding Σ (U * V * A) R) : iProp Σ :=
      (□ ∀ v args p d r prev old w,
        ⌜represents v d ∧ arguments args r ∧ supported r⌝ -∗
        slot p prev None -∗ errno old -∗ runtime w None -∗
        run entry (v,args,p) (λ z, ∃ out written final after,
          ⌜format m r d w out written after⌝ ∗ output z (result_text out) ∗
          slot p prev written ∗ errno final ∗ runtime after (pending out)))%I.

    Definition release_spec (entry : binding Σ R unit) : iProp Σ :=
      (□ ∀ z data, output z data -∗ run entry z (λ _, emp))%I.

    Definition discarded p d r prev w : iProp Σ :=
      (∃ out written final after, ⌜format m r d w out written after⌝ ∗
        slot p prev written ∗ errno final ∗ runtime after (pending out))%I.

    (* Releasing the text, including the null no-op, leaves the type
       output and Python exception indicator available to the client. *)
    Lemma run_discard entry free v args p d r prev old w :
      represents v d -> arguments args r -> supported r ->
      format_spec entry -∗ release_spec free -∗ slot p prev None -∗
      errno old -∗ runtime w None -∗
      run entry (v,args,p) (λ z, run free z (λ _, discarded p d r prev w)).
    Proof.
      iIntros (Hv Ha Hr) "#Hapi #Hfree Hp Herr Hw".
      iPoseProof ("Hapi" $! v args p d r prev old w with "[] Hp Herr Hw") as "H"; first done.
      iApply (run_wand with "H"). iIntros (z) "H".
      iDestruct "H" as (out written final after Hformat) "[Hout H]".
      iApply (run_wand with "(Hfree Hout)"). iIntros (_) "_".
      iExists out, written, final, after. by iFrame.
    Qed.
  End Printing.
End Conversion.
