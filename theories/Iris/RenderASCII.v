From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Codecs Representation RenderASCII.
From SnakeEyes.Iris Require Import Contract Effects Methods Publication OperatorPhase ObjectCall Loan.
Require SnakeEyes.Iris.Representation.

Section Rendering.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable model : render_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable release : O -> option E -> W -> W -> Prop.
  Local Notation cm := (codecs model).
  Local Notation result := (api_result O E).
  Local Notation value := (binding Σ O result).
  Local Notation refs := (success_refs hold).

  Definition encode_spec (encoder : value) : iProp Σ :=
    (□ ∀ obj s w, ⌜string_view (strings cm) w obj s⌝ -∗ ⌜all_ascii s = false⌝ -∗
      hold obj -∗ runtime w None -∗
      run_effect runtime encoder obj (encode_backslash cm obj (escape_ascii s)) w
        (λ out _, hold obj ∗ refs out))%I.

  Definition decode_spec (decoder : value) : iProp Σ :=
    (□ ∀ raw data w, ⌜buffer cm Bytes w raw = Some data⌝ -∗ ⌜Forall ascii_range data⌝ -∗
      hold raw -∗ runtime w None -∗ run_effect runtime decoder raw (decode_buffer cm raw data) w
        (λ out _, hold raw ∗ refs out))%I.

  Definition drop_spec (drop : binding Σ O unit) : iProp Σ :=
    (□ ∀ obj err w, hold obj -∗ runtime w err -∗ run drop obj
      (λ _, ∃ after, ⌜release obj err w after⌝ ∗ runtime after err))%I.

  Definition copy_spec (copy : value) : iProp Σ :=
    (□ ∀ obj s w, ⌜string_view (strings cm) w obj s⌝ -∗ ⌜all_ascii s = false⌝ -∗
      hold obj -∗ runtime w None -∗
      run_effect runtime copy obj (ascii_result model obj s) w (λ out _, refs out))%I.

  Definition copy_binding (encoder decoder : value) (drop : binding Σ O unit) : value :=
    chain_binding (cleanup_binding encoder drop) (cleanup_binding decoder drop).

  (* The text is released before decoding the bytes. A text subclass
     finalizer may therefore change the world visible to the decoder. *)
  Lemma run_copy encoder decoder drop obj s w :
    keep_encoded cm release -> string_view (strings cm) w obj s -> all_ascii s = false ->
    encode_spec encoder -∗ decode_spec decoder -∗ drop_spec drop -∗ hold obj -∗ runtime w None -∗
    run_effect runtime (copy_binding encoder decoder drop) obj
      (copy_path cm release obj (escape_ascii s)) w (λ out _, refs out).
  Proof.
    iIntros (Hkeep Hview Hnonascii) "#Hencode #Hdecode #Hdrop Ho Hw".
    iApply (run_chain runtime (cleanup_binding encoder drop) (cleanup_binding decoder drop) obj
      (cleanup release obj (encode_backslash cm obj (escape_ascii s)))
      (λ raw, cleanup release raw (decode_buffer cm raw (escape_ascii s)))
      w (λ out _, refs out) (λ out _, refs out) with "[Ho Hw] [] []").
    - iApply (run_cleanup with "(Hencode [//] [//] Ho Hw)").
      iIntros (out mid _) "[Ho Hv] Hw".
      iApply (run_wand drop with "(Hdrop Ho Hw)"). iIntros (_) "H".
      iDestruct "H" as (after Hrelease) "Hw". iExists after. by iFrame.
    - done.
    - iIntros (raw mid Hencoded) "Hraw Hw". destruct Hencoded as (first & Henc & Hrelease).
      pose proof (Hkeep _ _ _ _ _ _ Henc Hrelease) as Hbuffer.
      pose proof (escape_ascii_range _ (proj2 Hview)) as Hrange.
      iApply (run_cleanup with "(Hdecode [//] [//] Hraw Hw)").
      iIntros (out last _) "[Hraw Hv] Hw".
      iApply (run_wand drop with "(Hdrop Hraw Hw)"). iIntros (_) "H".
      iDestruct "H" as (after Hdrop) "Hw". iExists after. by iFrame.
  Qed.

  Lemma implement_copy encoder decoder drop :
    keep_encoded cm release -> keep_decoded cm release -> copy_refines model release ->
    encode_spec encoder -∗ decode_spec decoder -∗ drop_spec drop -∗
    copy_spec (copy_binding encoder decoder drop).
  Proof.
    intros Henc Hdec Hrefines. iIntros "#Hencode #Hdecode #Hdrop !>" (obj s w Hview Htest) "Ho Hw".
    iPoseProof (run_copy encoder decoder drop obj s w Henc Hview Htest
      with "Hencode Hdecode Hdrop Ho Hw") as "H".
    iApply (run_wand with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hpath) "[Hv Hw]". iExists after. iFrame.
    iPureIntro. rewrite /ascii_result. unfold all_ascii in Htest. rewrite Htest.
    split; first by apply Hrefines.
    destruct out as [y|e]; last done.
    exact (copy_path_success cm release obj _ w y after Hdec (escape_ascii_range _ (proj2 Hview)) Hpath).
  Qed.

  Definition inspect_spec (inspect : binding Σ O bool) : iProp Σ :=
    (□ ∀ obj s w, ⌜string_view (strings cm) w obj s⌝ -∗ hold obj -∗ runtime w None -∗
      run inspect obj (λ flag, ⌜flag = all_ascii s⌝ ∗ hold obj ∗ runtime w None))%I.

  Definition ascii_binding (repr : binding Σ (option O) result)
      (inspect : binding Σ O bool) (copy : value) : binding Σ (option O) result.
  Proof.
    refine {| run := λ arg Φ, run repr arg (λ out, match out with
      | Raised e => Φ (Raised e)
      | Returned obj => run inspect obj
          (λ plain, if plain then Φ (Returned obj) else run copy obj Φ)
      end) |}.
    iIntros (arg Φ Ψ) "H Hk". iApply (run_wand repr with "H").
    iIntros ([obj|e]) "H"; last by iApply "Hk".
    iApply (run_wand inspect with "H").
    iIntros ([]) "H"; [by iApply "Hk"|by iApply (run_wand with "H Hk")].
  Defined.

  Lemma implement_ascii repr inspect copy :
    loan_operation runtime (accepted_ref hold) hold (render model Repr) repr -∗
    inspect_spec inspect -∗ copy_spec copy -∗
    loan_operation runtime (accepted_ref hold) hold (render model Ascii)
      (ascii_binding repr inspect copy).
  Proof.
    iIntros "#Hrepr #Hinspect #Hcopy !>" (arg w) "Ha Hw".
    iApply (run_wand repr with "(Hrepr Ha Hw)"). iIntros (out) "H".
    iDestruct "H" as (mid Hrepr) "([Ha Ho] & Hw)".
    destruct out as [obj|e]; last first.
    { iExists mid. iFrame. iPureIntro. by apply ReprFailure. }
    destruct (repr_string model arg w obj mid Hrepr) as (s & Hview).
    iApply (run_wand inspect with "(Hinspect [//] Ho Hw)"). iIntros (flag) "(-> & Ho & Hw)".
    destruct (all_ascii s) eqn:Hplain.
    - iExists mid. iFrame. iPureIntro.
      apply (EscapeRepr _ _ _ obj s mid); [done|done|].
      rewrite /ascii_result. unfold all_ascii in Hplain. by rewrite Hplain.
    - iApply (run_wand copy with "(Hcopy [//] [//] Ho Hw)"). iIntros (out) "H".
      iDestruct "H" as (after Hcopy) "[Hv Hw]". iExists after. iFrame.
      iPureIntro. by apply (EscapeRepr _ _ _ obj s mid).
  Qed.

  Lemma publish_ascii {P V Handle} (argument : P -> option O -> iProp Σ)
      resolve denotes (owns : Handle -> O -> iProp Σ) (publish : binding Σ result V) entry :
    loan_spec runtime argument (accepted_ref hold) resolve -∗
    publication_spec runtime hold denotes owns publish -∗
    loan_operation runtime (accepted_ref hold) hold (render model Ascii) entry -∗
    Iris.Representation.render_spec model runtime argument Ascii
      (owned_binding denotes owns (loan_binding resolve (publish_binding entry publish))).
  Proof. exact (publish_loan runtime argument (accepted_ref hold) hold resolve denotes owns
    publish (render model Ascii) entry). Qed.
End Rendering.
