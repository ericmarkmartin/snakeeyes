From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text IndexedInteger IndexedResult
  StringBuffers LongConversion RadixRoundTrip.
From SnakeEyes.Iris Require Import Contract Effects Argument Reference ObjectCall Temporary
  ReuseInput StringBuffers LongConversion IndexedResult RetainedBuffer.

Section Parsing.
  Context {Σ : gFunctors} {W O B E H P V A S : Type}.
  Variable parser : long_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owns : H -> O -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable name : B * P -> text -> iProp Σ.
  Variable slot : A -> B * P -> S -> option nat -> iProp Σ.
  Variable radix : V -> Z -> Prop.

  Definition parse_bytes data : effect W O E :=
    λ w out after, ∃ written, from_string parser data 0 w out after written.
  Definition parse_entry (entry : binding Σ (B * P * A * V) V) q zero :=
    reindex_binding entry (λ p, (p,q,zero)).

  Lemma parse_prefix entry q old zero :
    radix zero 0 ->
    (□ ∀ p, slot q p old None) -∗
    parse_spec parser runtime name slot radix (owned_binding denotes owns entry) -∗
    unary_spec runtime name parse_bytes
      (owned_binding denotes owns (parse_entry entry q zero)).
  Proof.
    intros Hz. iIntros "#Hq #Hapi !>" (p data w) "Hname Hw".
    iPoseProof ("Hapi" $! p q zero data old 0 w with "[//] Hname [] Hw") as "H"; first by iApply "Hq".
    iApply (run_wand entry with "H"). iIntros (v) "H".
    iDestruct "H" as (out) "[Href [Hname H]]".
    iDestruct "H" as (after written Hstep) "[_ Hw]".
    iExists out. iFrame "Href". iExists after. iFrame. iPureIntro. by exists written.
  Qed.
End Parsing.

Section Viewing.
  Context {Σ : gFunctors} {W O B E H V L : Type}.
  Variable buffers : buffer_model W O B E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owns : H -> O -> iProp Σ.
  Variable loan : B -> text -> V -> iProp Σ -> iProp Σ.
  Variable describes : V -> option B -> Prop.
  Variable size : L -> option V -> option Z -> iProp Σ.

  Definition fetch_entry (entry : binding Σ (H * L) V) q :=
    reindex_binding entry (λ h, (h,q)).

  Lemma view_utf8 entry q :
    (□ size q None None) -∗
    utf8_spec buffers runtime owns loan (λ v, describes v None) size entry -∗
    view_spec runtime owns (utf8_view buffers) loan describes (fetch_entry entry q).
  Proof.
    iIntros "#Hq #Hapi !>" (h x w) "Hx Hw".
    iPoseProof ("Hapi" $! h q None x w with "Hx Hq Hw") as "H".
    iApply (run_wand entry with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hstep) "[_ H]". iExists out,after. by iFrame.
  Qed.
End Viewing.

Section RoundTrip.
  Context {Σ : gFunctors} {W O B E H P V : Type}.
  Variable m : indexed_integer W O E.
  Variable f : formatter W O E.
  Variable buffers : buffer_model W O B E.
  Variable parser : long_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owns : H -> O -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable test_object : H -> iProp Σ.
  Variable radix : V -> Z -> Prop.
  Variable loan : B -> text -> V -> iProp Σ -> iProp Σ.
  Variable describes : V -> option B -> Prop.
  Variable test_buffer : B -> iProp Σ.
  Variable name : B * P -> text -> iProp Σ.
  Variable missing : V.
  Local Notation view := (utf8_view buffers).
  Local Notation drop := (LongConversion.release parser).
  Local Notation obj := (owned_binding (E:=E) denotes owns).
  Local Notation action := (RadixRoundTrip.roundtrip m f buffers parser).

  Definition post p x i w v :=
    (receiver p x ∗ owned_post runtime denotes owns (action x i w) v)%I.

  Theorem run_roundtrip make fetch parse release p i b x w :
    radix i b -> denotes missing None ->
    base_spec m f runtime receiver radix (obj make) -∗
    view_spec runtime owns view loan describes fetch -∗
    trade runtime owns view loan -∗ expose loan describes test_buffer name prefix -∗
    unary_spec runtime name (parse_bytes parser) (obj parse) -∗
    release_spec runtime denotes owns drop release -∗ owned_test owns test_object -∗
    receiver p x -∗ runtime w None -∗
    run make (p,i) (λ v,
      (⌜denotes v None⌝ ∗ ∀ z, ⌜denotes z None⌝ -∗ post p x b w z) ∨
      (∃ h, ⌜denotes v (Some h)⌝ ∗ test_object h ∗
        run fetch h (inspect describes test_buffer missing parse (λ r,
          ⌜∃ value, denotes r value⌝ ∗ run release v (λ _, post p x b w r)))))%I.
  Proof.
    iIntros (Hi Hmissing) "#Hmake #Hview Htrade Hexpose Hparse Hdrop #Htest Hp Hw".
    iPoseProof (implement_use runtime owns denotes missing view loan describes test_buffer
      name prefix (parse_bytes parser) fetch parse Hmissing with "Hview Htrade Hexpose Hparse") as "Huse".
    iPoseProof ("Hmake" $! p i b x w with "[//] Hp Hw") as "H".
    iApply (run_temporary runtime owns owns denotes test_object drop make
      (use_buffer describes test_buffer missing fetch parse) release id (p,i) w
      (receiver p x) (to_base m f x b) (use_text buffers parser) (post p x b w)
      with "H Hdrop [] [Huse] []").
    - iIntros "!>" (h obj) "Hown".
      iDestruct ("Htest" with "Hown") as "[$ $]". auto.
    - iIntros (h msg mid Hmake) "Hown Hp Hw".
      iDestruct "Huse" as "#Huse".
      iApply (run_effect_wand with "(Huse Hown Hw)"). by iIntros (out after _) "$"; iFrame.
    - by iIntros (v) "$ $".
  Qed.
End RoundTrip.
