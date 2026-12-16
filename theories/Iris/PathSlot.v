From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects PathConversion PathEncoding.
From SnakeEyes.Iris Require Import Contract Effects Methods Argument LengthConversion
  RootedOperation Realization RealizeEffects PathConversion PathDispatch PathEncoding.

(* A converter can be called again with a null argument to release
   a successful output. In the pinned implementation the pointer in
   the destination remains present during this drop. The separate
   erase step clears it only when control returns. *)
Section Slots.
  Context {Σ : gFunctors} {W O E L S : Type}.
  Variable m : path_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable saved : L -> S -> iProp Σ.
  Variable pointer : L -> O -> iProp Σ.
  Variable cleared : L -> iProp Σ.

  Definition argument (h : option O) (x : O) := (⌜h = Some x⌝ ∗ hold x)%I.
  Definition own p x := (pointer p x ∗ hold x)%I.

  Variable put : binding Σ (L * O) unit.
  Variable read : binding Σ L O.
  Variable release_slot : binding Σ (L * O) unit.
  Variable erase : binding Σ L unit.

  Definition slot_spec : iProp Σ :=
    (□ ((∀ p old x, saved p old -∗ run put (p,x) (λ _, pointer p x)) ∗
        (∀ p x, pointer p x -∗ run read p (λ y, ⌜y = x⌝ ∗ pointer p x)) ∗
        (∀ p x w err, pointer p x -∗ hold x -∗ runtime w err -∗
          run release_slot (p,x) (λ _, pointer p x ∗
            ∃ after, ⌜release m x err w after⌝ ∗ runtime after err)) ∗
        (∀ p x, pointer p x -∗ run erase p (λ _, cleared p))))%I.

  Section Converter.
    Variable entry : binding Σ O (api_result O E).

    Definition converter : binding Σ (option O * L) response.
    Proof.
      refine {| run := λ a Φ, match a.1 with
        | Some x => run entry x (λ out, match out with
          | Returned y => run put (a.2,y) (λ _, Φ Converted)
          | Raised _ => Φ Failed
          end)
        | None => run read a.2 (λ y, run release_slot (a.2,y)
            (λ _, run erase a.2 (λ _, Φ Cleaned)))
        end |}.
      iIntros ([[x|] p] Φ Ψ) "H Hk".
      - iApply (run_wand with "H"). iIntros ([y|e]) "H"; last by iApply "Hk".
        iApply (run_wand with "H"). iIntros (_) "H". by iApply "Hk".
      - iApply (run_wand with "H"). iIntros (y) "H".
        iApply (run_wand with "H"). iIntros (_) "H".
        iApply (run_wand with "H"). iIntros (_) "H". by iApply "Hk".
    Defined.

    Theorem implement_slot kind :
      slot_spec -∗ rooted_operation runtime hold (convert m kind) entry -∗
      converter_spec m runtime argument None saved own cleared kind converter.
    Proof.
      iIntros "#(Hput & Hread & Hdrop & Herase) #Hconvert". iSplit.
      - iIntros "!>" (h p old x w) "[-> Hx] Hp Hw".
        iApply (run_wand with "(Hconvert Hx Hw)"). iIntros (out) "H".
        iDestruct "H" as (after Hstep) "([Hx Hout] & Hw)".
        destruct out as [y|e].
        + iApply (run_wand with "(Hput Hp)"). iIntros (_) "Hp".
          iSplitL "Hx"; first by iFrame.
          iExists (Returned y),after. rewrite /output /own. by iFrame.
        + iSplitL "Hx"; first by iFrame. iExists (Raised e),after. by iFrame.
      - iIntros "!>" (p x w err) "[Hp Hx] Hw".
        iApply (run_wand with "(Hread Hp)"). iIntros (y) "[-> Hp]".
        iApply (run_wand with "(Hdrop Hp Hx Hw)"). iIntros (_) "[Hp Hlast]".
        iApply (run_wand with "(Herase Hp)"). iIntros (_) "Hp". by iFrame.
    Qed.

    Theorem realize_converter :
      realizable put -> realizable read -> realizable release_slot ->
      realizable erase -> realizable entry -> realizable converter.
    Proof.
      iIntros (Hput Hread Hdrop Herase Hcall [[x|] p] Φ) "H".
      - iMod (Hcall x _ with "H") as ([y|e]) "H"; last by iExists Failed.
        iMod (Hput (p,y) _ with "H") as (_) "H". by iExists Converted.
      - iMod (Hread p _ with "H") as (y) "H".
        iMod (Hdrop (p,y) _ with "H") as (_) "H".
        iMod (Herase p _ with "H") as (_) "H". by iExists Cleaned.
    Qed.

  End Converter.

  Theorem implement_converter kind s codec :
    valid_transcode m kind ->
    services m runtime hold s -∗ codec_spec m kind runtime hold codec -∗ slot_spec -∗
    converter_spec m runtime argument None saved own cleared kind
      (converter (convert_entry m kind runtime s codec)).
  Proof.
    iIntros (Hvalid) "Hs Hcodec Hslots".
    iApply (implement_slot with "Hslots"). by iApply (implement_convert with "Hs Hcodec").
  Qed.
End Slots.
