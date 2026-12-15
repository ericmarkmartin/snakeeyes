From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Codecs WideText BuildStrings.
From SnakeEyes.Iris Require Import Contract Effects Codecs WideText BuildInput Bind.

Section Text.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable cm : codec_model W O E.
  Variable wm : wide_model W O E.
  Variable none : O.
  Variable runtime : W -> option E -> iProp Σ.
  Local Notation answer := (api_result O E).
  Variable null : binding Σ unit answer.
  Variable copy decode wide : binding Σ (text * Z) answer.

  (* The decoder supplies the exact slice visible to the constructor.
     All three calls receive the actual length, even if it was obtained
     by scanning for a terminator or the original count was negative. *)
  Definition build : binding Σ input answer :=
    dispatch (λ a, match data a with
      | None => invoke null tt finish
      | Some s =>
          let op := match format_kind a with
                    | ByteString => copy | WideString => wide | _ => decode end in
          invoke op (s,character_count s) finish
      end).

  Definition bytes (s data : text) : iProp Σ := ⌜s = data⌝%I.
  Definition characters (s : text) (_ : Z) (data : option text) : iProp Σ := ⌜data = Some s⌝%I.

  Definition primitives :=
    (make_spec runtime (λ _ : unit, succeed none) null ∗
     sized_input_spec cm runtime bytes eq (CopyBytes Bytes) copy ∗
     sized_input_spec cm runtime bytes eq (DecodeText UTF8) decode ∗
     from_spec wm runtime eq characters wide)%I.

  Lemma run_bytes kind op s w :
    sized_input_spec cm runtime bytes eq kind op -∗ runtime w None -∗
    run_effect runtime op (s,character_count s) (input_call cm kind s) w (λ _ _, emp).
  Proof.
    iIntros "#H Hw". iPoseProof ("H" $! s (character_count s) s w with "[//] [//] Hw") as "Hcall".
    iApply (run_effect_wand with "Hcall"). by iIntros (out after _) "_".
  Qed.

  Theorem make_string :
    primitives -∗ make_spec runtime (convert cm wm none) build.
  Proof.
    iIntros "(#Hnull & #Hcopy & #Hdecode & #Hwide) !>". iIntros ([k n [s|]] w) "Hw".
    - destruct k.
      all: try by iApply (run_bytes (DecodeText UTF8) decode s w with "Hdecode Hw").
      + by iApply (run_bytes (CopyBytes Bytes) copy s w with "Hcopy Hw").
      + iPoseProof ("Hwide" $! (s,character_count s) (Some s,character_count s) w
          with "[] Hw") as "H".
        { iSplit; last done. iPureIntro. split; first done. by left. }
        iApply (run_wand with "H"). iIntros (out) "H".
        iDestruct "H" as (after Hstep) "[_ Hw]". iExists after. by iFrame.
    - by iApply ("Hnull" $! tt w with "Hw").
  Qed.

  Context {F V : Type}.
  Variable format : F -> input -> iProp Σ.
  Variable source : V -> input -> iProp Σ.

  Theorem implement_string read :
    BuildInput.read_spec format source read -∗ primitives -∗
    spec runtime format source (convert cm wm none) (implement read build).
  Proof.
    iIntros "Hread Hbuild". iApply (from_read with "Hread"). by iApply make_string.
  Qed.
End Text.
