From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed.
From SnakeEyes.Iris Require Import Contract Effects Reference OptionalObject.

Section Array.
  Context {Σ : gFunctors} {W O E H V I : Type}.
  Variable model : array_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owns : H -> O -> iProp Σ.
  Variable index : I -> Z -> Prop.
  Variable denotes : V -> option H -> Prop.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> H.

  Definition read_result (strong : bool) after item v :=
    (⌜current_borrow denotes live address after item v⌝ ∗
      if strong then optional_owned denotes owns item v else emp)%I.

  Definition read_spec family strong (entry : binding Σ (H * I) V) : iProp Σ :=
    (□ ∀ p i items x w n, ⌜index i n⌝ -∗ ⌜contents model family w x = Some items⌝ -∗
      receiver p x -∗ runtime w None -∗ run entry (p,i) (λ v, receiver p x ∗ ∃ out after,
        ⌜array_read model items w n out after⌝ ∗
        read_result strong after (encode_result (@Some O) None out).1 v ∗
        runtime after (pending_error out)))%I.

  (* A known hit fixes both the selected identity and the world in which
     the returned handle is live. Only strong reads transfer a root. *)
  Lemma run_hit family strong get p i items x w n y :
    index i n -> contents model family w x = Some items -> at_index items n = Some y ->
    read_spec family strong get -∗ receiver p x -∗ runtime w None -∗
    run get (p,i) (λ v, receiver p x ∗ read_result strong w (Some y) v ∗ runtime w None)%I.
  Proof.
    iIntros (Hi Hitems Hhit) "#Hget Hp Hw".
    iPoseProof ("Hget" $! p i items x w n with "[//] [//] Hp Hw") as "H".
    iApply (run_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hread) "[Href Hw]".
    inversion Hread; subst; last congruence. by iFrame; simplify_eq.
  Qed.

  Lemma run_promote family get retain p i items x w n :
    index i n -> contents model family w x = Some items ->
    read_spec family false get -∗ promote_spec runtime denotes owns live address retain -∗
    receiver p x -∗ runtime w None -∗
    run get (p,i) (λ v, run retain v (λ r, receiver p x ∗
      owned_post runtime denotes owns (array_read model items w n) r))%I.
  Proof.
    iIntros (Hi Hitems) "#Hget #Hretain Hp Hw".
    iPoseProof ("Hget" $! p i items x w n with "[//] [//] Hp Hw") as "H".
    iApply (run_wand with "H"). iIntros (v) "[Hp H]".
    iDestruct "H" as (out after Hstep) "[[%Hlive _] Hw]".
    iPoseProof ("Hretain" $! v (encode_result (@Some O) None out).1 after (pending_error out)
      with "[//] Hw") as "H".
    iApply (run_wand with "H"). iIntros (r) "[Href Hw]". iFrame "Hp".
    iExists out, after. iSplit; first done. destruct out; by iFrame.
  Qed.

  Variable argument : H -> option O -> iProp Σ.
  Variable retained : option O -> H -> iProp Σ.
  Local Notation setter := (binding Σ (H * I * H) (api_result unit E)).

  (* Set consumes the incoming reference even on rejection. Insertion
     only borrows it, and returns the caller's loan on either exit. *)
  Definition list_set_spec (entry : setter) : iProp Σ :=
    (□ ∀ p i q items x y w n, ⌜index i n⌝ -∗ ⌜contents model ListPayload w x = Some items⌝ -∗
      receiver p x -∗ retained (Some y) q -∗ runtime w None -∗
      run_effect runtime entry (p,i,q) (λ before, list_replace model x items before n y)
        w (λ _ _, receiver p x))%I.

  Definition list_insert_spec (entry : setter) : iProp Σ :=
    (□ ∀ p i q items x y w n, ⌜index i n⌝ -∗ ⌜contents model ListPayload w x = Some items⌝ -∗
      receiver p x -∗ receiver q y -∗ runtime w None -∗
      run_effect runtime entry (p,i,q) (λ before, array_insert model x items before n y)
        w (λ _ _, receiver q y ∗ receiver p x))%I.

  Lemma run_retain_set inc set p i q items x y w n :
    index i n -> contents model ListPayload w x = Some items ->
    retain_spec runtime argument retained inc -∗ list_set_spec set -∗
    receiver p x -∗ argument q (Some y) -∗ runtime w None -∗
    run inc q (λ _, run_effect runtime set (p,i,q) (λ before, list_replace model x items before n y)
      w (λ _ _, argument q (Some y) ∗ receiver p x))%I.
  Proof.
    iIntros (Hi Hitems) "#Hinc #Hset Hp Hq Hw".
    iApply (run_wand with "(Hinc Hq Hw)"). iIntros (_) "(Hq & Hin & Hw)".
    iPoseProof ("Hset" $! p i q items x y w n with "[//] [//] Hp Hin Hw") as "H".
    iApply (run_effect_wand with "H"). by iIntros (out after Hout) "$".
  Qed.
End Array.
