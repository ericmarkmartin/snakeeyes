From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects PathConversion PathEncoding.
From SnakeEyes.Iris Require Import Contract Argument LengthConversion Realization
  RealizeEffects StateStep PathConversion PathDispatch PathEncoding PathSlot.

Section Cells.
  Context {Σ : gFunctors} {W O E : Type} `{!ghost_varG Σ (option O)}.
  Implicit Types (p : gname) (x : O).
  Definition cell p old := ghost_var p 1 (old : option O).
  Definition pointer p x := cell p (Some x).
  Definition cleared p := cell p None.

  Definition write : binding Σ (gname * O) unit :=
    step (λ a old, cell a.1 old) (λ _ _, tt) (λ a _, pointer a.1 a.2).
  Definition load := step pointer (λ _ x, x) pointer.
  Definition erase := step pointer (λ _ _, tt) (λ p _, cleared p).

  Lemma write_available : realizable write.
  Proof.
    apply realize_step. iIntros ([p x] old) "Hp".
    by iApply (ghost_var_update (Some x) with "Hp").
  Qed.
  Lemma load_available : realizable load.
  Proof. apply realize_step. by iIntros (p x) "$". Qed.
  Lemma erase_available : realizable erase.
  Proof.
    apply realize_step. iIntros (p x) "Hp". by iApply (ghost_var_update None with "Hp").
  Qed.

  Variable m : path_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable s : path_services Σ O E.
  Definition drop_from := reindex_binding (drop s) (@snd gname O).

  Lemma cells_ok : drops m runtime hold s -∗
    slot_spec m runtime hold cell pointer cleared write load drop_from erase.
  Proof.
    iIntros "#Hdrop !>". iSplitL.
    - iIntros (p old x) "Hp". iExists old. iFrame. by iIntros "$".
    - iSplitL.
      + iIntros (p x) "Hp". iExists x. iFrame. by iIntros "$".
      + iSplitL.
        * iIntros (p x w err) "Hp Hx Hw".
          iApply (run_wand with "(Hdrop Hx Hw)"). iIntros (_) "H". by iFrame.
        * iIntros (p x) "Hp". iExists x. iFrame. by iIntros "$".
  Qed.

  Variable kind : path_kind.
  Variable codec : binding Σ (O * Text.text) (api_result O E).
  Definition entry :=
    converter write load drop_from erase (convert_entry m kind runtime s codec).

  Theorem entry_ok :
    valid_transcode m kind ->
    services m runtime hold s -∗ codec_spec m kind runtime hold codec -∗
    converter_spec m runtime (argument hold) None cell (own hold pointer) cleared kind entry.
  Proof.
    iIntros (Hvalid) "#Hs #Hcodec".
    iApply (implement_converter with "Hs Hcodec"); first done.
    iDestruct "Hs" as "#(_ & _ & _ & Hdrop & _)". by iApply cells_ok.
  Qed.

  Theorem entry_available :
    available s -> realizable codec -> realizable entry.
  Proof.
    intros Hav Hcodec. apply realize_converter;
      [apply write_available|apply load_available| |apply erase_available|by apply realize_convert].
    apply realize_reindex. by destruct Hav as (_ & _ & _ & Hd & _).
  Qed.
End Cells.
