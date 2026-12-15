From Stdlib Require Import List Bool ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Indexed Text.
From SnakeEyes.Iris Require Import Contract Effects.
Local Open Scope Z_scope.

Section Text.
  Context {Σ : gFunctors} {W O E H I F C B : Type}.
  Variable model : text_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable index : I -> Z -> Prop.
  Variable integer : F -> Z -> Prop.
  Variable character : C -> Z -> Prop.
  Variable terminated buffer : B -> text -> iProp Σ.
  Local Notation object := (api_result O E).
  Local Notation number := (api_result Z E).

  Definition argument p w x s := (receiver p x ∗ ⌜string_view model w x s⌝)%I.

  Definition ordinal_spec (entry : binding Σ F object) : iProp Σ :=
    (□ ∀ i n w, ⌜integer i n⌝ -∗ runtime w None -∗
      run_effect runtime entry i (ordinal model n) w (λ _ _, emp))%I.

  Definition read_spec (entry : binding Σ (H * I) number) : iProp Σ :=
    (□ ∀ p i x s n w, ⌜index i n⌝ -∗ argument p w x s -∗ runtime w None -∗
      run_effect runtime entry (p,i) (read_char model s n) w (λ _ _, receiver p x))%I.

  Definition from_object_spec (entry : binding Σ H object) : iProp Σ :=
    (□ ∀ p x s w, argument p w x s -∗ runtime w None -∗
      run_effect runtime entry p (from_object model x s) w (λ _ _, receiver p x))%I.

  Definition identifier_spec (entry : binding Σ H bool) : iProp Σ :=
    (□ ∀ p x s w, argument p w x s -∗ runtime w None -∗
      run entry p (λ r, receiver p x ∗ ⌜r = identifier model s⌝ ∗ runtime w None))%I.

  Definition substring_spec (entry : binding Σ (H * I * I) object) : iProp Σ :=
    (□ ∀ p i j x s a b w, ⌜index i a⌝ -∗ ⌜index j b⌝ -∗
      argument p w x s -∗ runtime w None -∗
      run_effect runtime entry (p,i,j) (substring model x s a b) w (λ _ _, receiver p x))%I.

  Definition binary_spec {A} (action : text -> text -> effect W A E)
      (entry : binding Σ (H * H) (api_result A E)) : iProp Σ :=
    (□ ∀ p q x y s t w, argument p w x s -∗ argument q w y t -∗ runtime w None -∗
      run_effect runtime entry (p,q) (action s t) w (λ _ _, receiver p x ∗ receiver q y))%I.

  (* A comparison returning -1 is a normal, successful result. *)
  Definition compare_spec := binary_spec (λ s t, succeed (compare_text s t)).
  Definition contains_spec := binary_spec (λ s t, answer model true (contains_text s t)).
  Definition concat_spec := binary_spec (λ s t, build model (s ++ t)).

  Definition bytes_spec (ascii : bool) (entry : binding Σ (H * B) Z) : iProp Σ :=
    (□ ∀ p q x s bytes w, ⌜ascii = true -> Forall (λ n, n < 128) bytes⌝ -∗
      argument p w x s -∗ terminated q bytes -∗ runtime w None -∗
      run entry (p,q) (λ r, receiver p x ∗ terminated q bytes ∗
        ⌜r = if ascii then compare_ascii s bytes else equal_utf8_at model w x s bytes⌝ ∗
        runtime w None))%I.

  Definition sized_spec (entry : binding Σ (H * B * I) Z) : iProp Σ :=
    (□ ∀ p q i x s bytes w, ⌜index i (character_count bytes)⌝ -∗
      argument p w x s -∗ buffer q bytes -∗ runtime w None -∗
      run entry (p,q,i) (λ r, receiver p x ∗ buffer q bytes ∗
        ⌜r = equal_utf8_at model w x s bytes⌝ ∗ runtime w None))%I.

  Definition query_step request s t a b :=
    answer model (allocates request) (search request s t a b).

  Definition count_spec (entry : binding Σ (H * H * I * I) number) : iProp Σ :=
    (□ ∀ p q i j x y s t a b w, ⌜index i a⌝ -∗ ⌜index j b⌝ -∗
      argument p w x s -∗ argument q w y t -∗ runtime w None -∗
      run_effect runtime entry (p,q,i,j) (query_step Count s t a b) w
        (λ _ _, receiver p x ∗ receiver q y))%I.

  Definition search_spec (choose : Z -> query)
      (entry : binding Σ (H * H * I * I * F) number) : iProp Σ :=
    (□ ∀ p q i j d x y s t a b dir w, ⌜index i a⌝ -∗ ⌜index j b⌝ -∗
      ⌜integer d dir⌝ -∗ argument p w x s -∗ argument q w y t -∗ runtime w None -∗
      run_effect runtime entry (p,q,i,j,d) (query_step (choose dir) s t a b) w
        (λ _ _, receiver p x ∗ receiver q y))%I.

  Definition find_char_spec (entry : binding Σ (H * C * I * I * F) Z) : iProp Σ :=
    (□ ∀ p c i j d x s ch a b dir w, ⌜character c ch⌝ -∗ ⌜index i a⌝ -∗ ⌜index j b⌝ -∗
      ⌜integer d dir⌝ -∗ argument p w x s -∗ runtime w None -∗
      run entry (p,c,i,j,d) (λ r, receiver p x ∗
        ⌜r = search (Find dir) s [ch] a b⌝ ∗ runtime w None))%I.

  Lemma run_read_known entry p i x s n w c :
    index i n -> at_index s n = Some c ->
    read_spec entry -∗ argument p w x s -∗ runtime w None -∗
    run entry (p,i) (λ out, ⌜out = Returned c⌝ ∗ receiver p x ∗ runtime w None)%I.
  Proof.
    iIntros (Hi Hc) "#Hapi Hp Hw".
    iPoseProof ("Hapi" $! p i x s n w with "[//] Hp Hw") as "H".
    iApply (run_wand with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hout) "H".
    rewrite /read_char Hc in Hout. destruct Hout as [-> ->]. by iFrame.
  Qed.

  Lemma run_exact_object entry p x s w :
    exact_string model w x = true ->
    from_object_spec entry -∗ argument p w x s -∗ runtime w None -∗
    run entry p (λ out, ⌜out = Returned x⌝ ∗ receiver p x ∗ runtime w None)%I.
  Proof.
    iIntros (Hx) "#Hapi Hp Hw".
    iApply (run_wand with "(Hapi Hp Hw)"). iIntros (out) "H".
    iDestruct "H" as (after Hout) "H".
    rewrite /from_object Hx in Hout. destruct Hout as [-> ->]. by iFrame.
  Qed.

  Lemma run_sized_known entry p q i x s data w n :
    index i (character_count data) -> equal_utf8_at model w x s data = n ->
    sized_spec entry -∗ argument p w x s -∗ buffer q data -∗ runtime w None -∗
    run entry (p,q,i) (λ r, ⌜r = n⌝ ∗ receiver p x ∗ buffer q data ∗ runtime w None)%I.
  Proof.
    iIntros (Hi <-) "#Hapi Hp Hq Hw".
    iApply (run_wand with "(Hapi [//] Hp Hq Hw)"). iIntros (r) "($ & $ & $ & $)".
  Qed.
End Text.
