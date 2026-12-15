From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Text Memory SurrogateEscape LocaleStrings.
From SnakeEyes.Iris Require Import Contract Memory.

Section LocaleStrings.
  Context {Σ : gFunctors} {P B : Type}.
  Variable null : P.
  Variable maximum : Z.
  Variable configured : configuration -> iProp Σ.
  Variable source : direction -> P -> text -> iProp Σ.
  Variable size : P -> option Z -> iProp Σ.
  Variable owned : configuration -> direction -> text -> P -> text -> iProp Σ.
  Variable block : allocation_domain -> P -> list B -> iProp Σ.
  Variable test : P -> iProp Σ.
  Local Notation operation := (binding Σ (P * option P) P).

  Definition slot output n : iProp Σ :=
    match output with None => emp%I | Some a => size a n end.

  Definition transfer config op input p out : iProp Σ :=
    match out with
    | Converted data => (⌜p ≠ null⌝ ∗ owned config op input p data)%I
    | _ => ⌜p = null⌝%I
    end.

  Definition convert_spec op (entry : operation) : iProp Σ :=
    (□ ∀ config p output input, ⌜input_ok op input⌝ -∗
      configured config -∗ source op p input -∗ slot output None -∗
      run entry (p,output) (λ q, configured config ∗ source op p input ∗
        ∃ out, ⌜convert config op input out⌝ ∗
          slot output (Some (reported maximum op out)) ∗ transfer config op input q out))%I.

  (* The input to the encoder can borrow the decoded string. Returning
     that borrow reconstructs the full raw allocation, including unused
     capacity past its terminator. *)
  Definition borrow_raw : iProp Σ :=
    (□ ∀ bytes p wide, owned Utf8Mode ToWide bytes p wide -∗
       test p ∗ source ToBytes p wide ∗
       (source ToBytes p wide -∗ ∃ data, block RawDomain p data))%I.

  Definition copy_result bytes q : iProp Σ :=
    (⌜q = null⌝ ∨ (⌜q ≠ null⌝ ∗ owned Utf8Mode ToBytes (decode bytes) q bytes))%I.

  Lemma run_roundtrip decoder encoder drop p data :
    input_ok ToWide data ->
    convert_spec ToWide decoder -∗ convert_spec ToBytes encoder -∗
    free_spec null block RawDomain drop -∗ borrow_raw -∗
    configured Utf8Mode -∗ source ToWide p data -∗
    run decoder (p,None) (λ q, source ToWide p data ∗
      ((⌜q = null⌝ ∗ configured Utf8Mode) ∨
       (⌜q ≠ null⌝ ∗ test q ∗ run encoder (q,None) (λ r,
         run drop q (λ _, configured Utf8Mode ∗ copy_result data r)))))%I.
  Proof.
    iIntros (Hinput) "#Hdecode #Hencode #Hdrop #Hborrow Hready Hp".
    iPoseProof ("Hdecode" $! Utf8Mode p None data with "[//] Hready Hp []") as "Hcall"; first done.
    iApply (run_wand with "Hcall"). iIntros (q) "(Hready & $ & H)".
    iDestruct "H" as (out Hdecode) "[_ Howned]".
    destruct out as [wide| |i]; try (iLeft; by iFrame).
    destruct (decode_success _ _ Hdecode) as [-> Hwide].
    iRight. iDestruct "Howned" as "[$ Howned]".
    iDestruct ("Hborrow" with "Howned") as "($ & Hwide & Hback)".
    iPoseProof ("Hencode" $! Utf8Mode q None (decode data) with "[//] Hready Hwide []")
      as "Hcall"; first done.
    iApply (run_wand with "Hcall"). iIntros (r) "(Hready & Hwide & H)".
    iDestruct "H" as (out Hencode) "[_ Hencoded]".
    iDestruct ("Hback" with "Hwide") as (storage) "Hblock".
    iPoseProof ("Hdrop" $! q (Some storage) with "Hblock") as "Hfree".
    iApply (run_wand with "Hfree").
    iIntros (ignored) "_". iFrame "Hready".
    destruct (encode_after_decode _ _ Hinput Hencode) as [->| ->];
      [by iLeft|by iRight].
  Qed.
End LocaleStrings.
