From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import StringBuffers SysOutput UnicodeFormat FormatStream.
From SnakeEyes.Iris Require Import Contract.
Require SnakeEyes.Iris.Reference SnakeEyes.Iris.FormatStream SnakeEyes.Iris.SavedIndicator.
From SnakeEyes.CAPI Require Import Binding Reference Exception Forward BuildInput BuildCall
  Vararg FormatArgs UnicodeFormat.
Local Open Scope list_scope.

Section Format.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : output_model W O E.
  Variable buffers : buffer_model W O loc E.
  Variable u : model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver unicode : loc -> O -> iProp Σ.
  Local Notation borrowed := (loans receiver unicode).

  Definition direct ks := BuildCall.physical (Σ:=Σ) (args (O:=O)) ks.
  Definition given ks := Iris.FormatStream.given fmt (direct ks) borrowed.
  Definition binding_of entry : binding Σ (format_arg * list val) unit :=
    projected_binding (build_call entry) (λ _, tt).
  Definition api channel ks entry :=
    Iris.FormatStream.spec m buffers channel runtime fmt (direct ks) borrowed
      (operation u) (binding_of entry).

  Lemma wp_out channel ks client entry name names :
    length names = length ks -> forwards (params name names ks) entry ->
    fntbl_entry client (void_forwarder (params name names ks) entry) -∗
    api channel ks entry -∗ api channel ks client.
  Proof.
    iIntros (Hlen Hforward) "#Hfn #Hapi !>". iIntros ([f vs] x saved w) "Hin Hw".
    iDestruct "Hin" as "(Hf & %Hvs & Hin)".
    iApply (wp_forward_void (params name names ks) client entry
      (val_of_loc f.1 :: vs) _ Hforward with "Hfn").
    - destruct Hvs as [Hks Hargs]. constructor; first apply pointer_arg.
      by eapply all_typed; eauto.
    - iApply ("Hapi" $! (f,vs) x saved w with "[Hf Hin] Hw"). by iFrame.
  Qed.

  Lemma wp_format channel ks entry f vs x saved w :
    kinds x = ks -> Forall2 denotes vs (args x) ->
    api channel ks entry -∗ fmt f x -∗ borrowed x -∗ runtime w saved -∗
    WP build_call entry (f,vs) {{ _, fmt f x ∗ borrowed x ∗ ∃ after,
      ⌜output m buffers channel (operation u x) saved w after⌝ ∗ runtime after saved }}.
  Proof.
    iIntros (Hks Hargs) "#Hentry Hf Hin Hw".
    iPoseProof ("Hentry" $! (f,vs) x saved w with "[Hf Hin] Hw") as "H"; first by iFrame.
    iApply (wp_wand with "H"). by iIntros (_) "[[$ [_ $]] $]".
  Qed.

  Variable owned_error : loc -> E -> iProp Σ.
  Definition captured channel ks f vs x saved w v :=
    (given ks (f,vs) x ∗ optional_ref owned_error saved v ∗ ∃ after,
      ⌜output m buffers channel (operation u x) saved w after⌝ ∗ runtime after None)%I.

  Theorem wp_capture_calls channel ks entry take f vs x saved w :
    api channel ks entry -∗ get_raised_spec runtime owned_error take -∗
    given ks (f,vs) x -∗ runtime w saved -∗
    WP build_call entry (f,vs) {{ _, WP Call (Val take) []
      {{ captured channel ks f vs x saved w }} }}.
  Proof.
    iIntros "Hentry Htake Hin Hw". iEval (rewrite get_raised_spec_equiv) in "Htake".
    iPoseProof (SavedIndicator.take_after runtime (discard m) (given ks)
      (Iris.FormatStream.action m buffers channel (operation u))
      (Iris.Reference.optional_owned pointer_value owned_error)
      (projected_binding (λ _ : unit, Call (Val take) []) id)
      (binding_of entry) (f,vs) x saved w with "Hentry Htake Hin Hw") as "H".
    iApply (wp_wand with "H"). iIntros (_) "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    rewrite /captured optional_ref_equiv. iExact "H".
  Qed.
End Format.
