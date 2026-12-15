From Stdlib Require Import ZArith List.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Ssize Text UnicodeErrors.
From SnakeEyes.Iris Require Import Contract Effects.

Definition written {E} (out : api_result Z E) :=
  match out with Returned n => Some n | Raised _ => None end.

Section UnicodeErrors.
  Context {Σ : gFunctors} {W O E H A S I V P B : Type} {limit : Z}.
  Variable m : unicode_error_model W O E limit.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable cell : A -> S -> option Z -> iProp Σ.
  Variable integer : I -> Z -> Prop.
  Variable ok : V -> Prop.
  Variable string : P -> text -> iProp Σ.
  Variable buffer : B -> text -> iProp Σ.

  Definition get_attr_spec kind attr (entry : binding Σ H (api_result O E)) : iProp Σ :=
    (□ ∀ p x e w, ⌜error_instance m kind w x e⌝ -∗ receiver p x -∗ runtime w None -∗
      run_effect runtime entry p (λ before, get_attr m kind attr before e) w
        (λ _ _, receiver p x))%I.

  (* A None write preserves the exact contents of the caller's slot.
     The binding reports the status separately from the written value. *)
  Definition get_position_spec kind side (entry : binding Σ (H * A) (api_result Z E)) : iProp Σ :=
    (□ ∀ p slot old x e w, ⌜error_instance m kind w x e⌝ -∗
      receiver p x -∗ cell slot old None -∗ runtime w None -∗
      run_effect runtime entry (p,slot) (λ before, get_position m kind side before e) w
        (λ out _, receiver p x ∗ cell slot old (written out)))%I.

  Definition set_position_spec kind side (entry : binding Σ (H * I) V) : iProp Σ :=
    (□ ∀ p i x e n w err, ⌜error_instance m kind w x e⌝ -∗
      ⌜integer i (ssize_value n)⌝ -∗ receiver p x -∗ runtime w err -∗
      run entry (p,i) (λ v, receiver p x ∗ ⌜ok v⌝ ∗ ∃ after,
        ⌜set_position m kind side x e n w after⌝ ∗ runtime after err))%I.

  Definition set_reason_spec kind (entry : binding Σ (H * P) (api_result unit E)) : iProp Σ :=
    (□ ∀ p q x e bytes w, ⌜error_instance m kind w x e⌝ -∗
      receiver p x -∗ string q bytes -∗ runtime w None -∗
      run_effect runtime entry (p,q) (set_reason m e bytes) w
        (λ _ _, receiver p x ∗ string q bytes))%I.

  Definition create_spec (entry : binding Σ (P * B * I * I * I * P) (api_result O E)) : iProp Σ :=
    (□ ∀ p q r size lo hi encoding bytes start stop reason w,
      ⌜integer size (Z.of_nat (length bytes))⌝ -∗
      ⌜integer lo (ssize_value start)⌝ -∗ ⌜integer hi (ssize_value stop)⌝ -∗
      string p encoding -∗ buffer q bytes -∗ string r reason -∗ runtime w None -∗
      run_effect runtime entry (p,q,size,lo,hi,r) (create m encoding bytes start stop reason) w
        (λ _ _, string p encoding ∗ buffer q bytes ∗ string r reason))%I.

  Lemma run_bad_input kind side get p slot old x e w why :
    error_instance m kind w x e -> read_member m kind Input w e = Raised why ->
    get_position_spec kind side get -∗ receiver p x -∗ cell slot old None -∗ runtime w None -∗
    run get (p,slot) (λ out, receiver p x ∗ cell slot old None ∗
      ∃ ex after, ⌜out = Raised ex ∧ attr_failure m Input why w ex after⌝ ∗
        runtime after (Some ex))%I.
  Proof.
    iIntros (Hx Hbad) "#Hget Hp Ha Hw".
    iPoseProof ("Hget" $! p slot old x e w with "[//] Hp Ha Hw") as "H".
    iApply (run_wand with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hread) "[[Hp Ha] Hw]".
    destruct (get_invalid_position _ _ _ _ _ _ _ _ Hbad Hread) as (ex & -> & Hex).
    iFrame "Hp Ha". iExists ex, after. by iFrame.
  Qed.

  Lemma run_roundtrip kind side put get p i slot old x e n w obj data :
    error_instance m kind w x e -> read_member m kind Input w e = Returned (obj,data) ->
    integer i (ssize_value n) ->
    set_position_spec kind side put -∗ get_position_spec kind side get -∗
    receiver p x -∗ cell slot old None -∗ runtime w None -∗
    run put (p,i) (λ v, ⌜ok v⌝ ∗ run get (p,slot) (λ out,
      ⌜out = Returned (clip side (character_count data) (ssize_value n))⌝ ∗
      receiver p x ∗ cell slot old (written out) ∗
      ∃ after, ⌜set_position m kind side x e n w after⌝ ∗ runtime after None))%I.
  Proof.
    iIntros (Hx Hobj Hi) "#Hput #Hget Hp Ha Hw".
    iPoseProof ("Hput" $! p i x e n w None with "[//] [//] Hp Hw") as "H".
    iApply (run_wand with "H"). iIntros (v) "(Hp & $ & H)".
    iDestruct "H" as (mid Hput) "Hw". have Hinstance := proj1 (proj2 Hput).
    iPoseProof ("Hget" $! p slot old x e mid with "[//] Hp Ha Hw") as "H".
    iApply (run_wand with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hget) "[[$ $] Hw]".
    destruct (set_get_position _ _ _ _ _ _ _ _ _ _ _ _ Hobj Hput Hget) as [-> ->].
    iSplit; first done. iExists mid. by iFrame.
  Qed.
End UnicodeErrors.
