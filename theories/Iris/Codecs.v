From Stdlib Require Import List ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs.
From SnakeEyes.Iris Require Import Contract Effects.
Require SnakeEyes.Iris.Text.

Section Codecs.
  Context {Σ : gFunctors} {W O E H B N I : Type}.
  Variable model : codec_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable terminated bytes : B -> text -> iProp Σ.
  Variable name : N -> option text -> iProp Σ.
  Variable index : I -> Z -> Prop.
  Let argument := Iris.Text.argument (strings model) receiver.
  Local Notation result := (api_result O E).

  Definition encoder_spec scheme (entry : binding Σ H result) : iProp Σ :=
    (□ ∀ p x s w, argument p w x s -∗ runtime w None -∗
      run_effect runtime entry p (encode model scheme None x s) w (λ _ _, receiver p x))%I.

  Definition named_encoder_spec (entry : binding Σ (H * N * N) result) : iProp Σ :=
    (□ ∀ p q r x s encoding errors w, argument p w x s -∗ name q encoding -∗
      name r errors -∗ runtime w None -∗
      run_effect runtime entry (p,q,r) (encode model (Named encoding) errors x s) w
        (λ _ _, receiver p x ∗ name q encoding ∗ name r errors))%I.

  Definition locale_encoder_spec (entry : binding Σ (H * N) result) : iProp Σ :=
    (□ ∀ p q x s errors w, argument p w x s -∗ name q errors -∗ runtime w None -∗
      run_effect runtime entry (p,q) (encode model Locale errors x s) w
        (λ _ _, receiver p x ∗ name q errors))%I.

  Definition unsized_spec kind (entry : binding Σ B result) :=
    unary_spec runtime terminated (input_call model kind) entry.

  Definition sized_input_spec kind (entry : binding Σ (B * I) result) : iProp Σ :=
    (□ ∀ p i data w, ⌜index i (character_count data)⌝ -∗ bytes p data -∗ runtime w None -∗
      run_effect runtime entry (p,i) (input_call model kind data) w (λ _ _, bytes p data))%I.

  (* A locale conversion reads a terminator even with a size argument.
     The UTF-8 and filesystem input profiles permit internal NULs. *)
  Definition source scheme := match scheme with Locale => terminated | _ => bytes end.

  Definition decoder_spec scheme (entry : binding Σ (B * I * N) result) : iProp Σ :=
    (□ ∀ p i q data errors w, ⌜index i (character_count data)⌝ -∗
      source scheme p data -∗ name q errors -∗ runtime w None -∗
      run_effect runtime entry (p,i,q) (decode_call model scheme errors data) w
        (λ _ _, source scheme p data ∗ name q errors))%I.

  Definition locale_decoder_spec (entry : binding Σ (B * N) result) : iProp Σ :=
    (□ ∀ p q data errors w, terminated p data -∗ name q errors -∗ runtime w None -∗
      run_effect runtime entry (p,q) (decode_call model Locale errors data) w
        (λ _ _, terminated p data ∗ name q errors))%I.

  Definition named_decoder_spec (entry : binding Σ (B * I * N * N) result) : iProp Σ :=
    (□ ∀ p i q r data encoding errors w, ⌜index i (character_count data)⌝ -∗
      bytes p data -∗ name q encoding -∗ name r errors -∗ runtime w None -∗
      run_effect runtime entry (p,i,q,r) (decode_call model (Named encoding) errors data) w
        (λ _ _, bytes p data ∗ name q encoding ∗ name r errors))%I.

  Lemma run_utf8_exact entry p x s w :
    utf8_exact model w x s -> encoder_spec UTF8 entry -∗ argument p w x s -∗ runtime w None -∗
    run_effect runtime entry p (encode model UTF8 None x s) w (λ out after, receiver p x ∗
      ⌜match out with
       | Returned obj => buffer model Bytes after obj = Some (flat_map utf8_char s)
       | Raised _ => True
       end⌝)%I.
  Proof.
    iIntros (Hexact) "#Hapi [Hp %Hview] Hw".
    iPoseProof ("Hapi" $! p x s w with "[Hp] Hw") as "H"; first by iFrame.
    iApply (run_effect_wand with "H"). iIntros (out after Hout) "$".
    destruct out as [obj|e]; last done.
    iPureIntro. destruct Hout as [_ [data [Hb Hrel]]].
    destruct (encode_utf8_exact model w x s data Hview Hexact Hrel) as [_ ->]. done.
  Qed.

  (* Invalid input can only be ruled out when the current error policy
     is known to propagate the error. *)
  Lemma run_invalid_utf8 entry p i q data errors w :
    index i (character_count data) -> ~ decodable UTF8 data ->
    strict_handler model w UTF8 errors ->
    decoder_spec UTF8 entry -∗ bytes p data -∗ name q errors -∗ runtime w None -∗
    run entry (p,i,q) (λ out, bytes p data ∗ name q errors ∗
      ∃ e after, ⌜out = Raised e ∧ decode_call model UTF8 errors data w out after⌝ ∗
        runtime after (Some e))%I.
  Proof.
    iIntros (Hi Hbad Hstrict) "#Hapi Hp Hq Hw".
    iPoseProof ("Hapi" $! p i q data errors w with "[//] Hp Hq Hw") as "H".
    iApply (run_wand with "H"). iIntros ([obj|e]) "H";
      iDestruct "H" as (after Hout) "[[$ $] Hw]".
    - destruct Hout as [_ [s [[_ Hs] Hrel]]]. exfalso. apply Hbad.
      exists s. split; [exact Hs|by apply Hrel; left].
    - iExists e, after. by iFrame.
  Qed.
End Codecs.
