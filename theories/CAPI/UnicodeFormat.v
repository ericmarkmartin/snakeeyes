From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Writer UnicodeFormat.
From SnakeEyes.CAPI Require Import Forward Reference BuildInput BuildCall FormatArgs.
Require SnakeEyes.CAPI.Vararg SnakeEyes.CAPI.VaList.

Section Format.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver unicode owned : loc -> O -> iProp Σ.
  Local Notation borrowed := (loans receiver unicode).

  Definition operation (x : input O) := UnicodeFormat.format m (logical <$> x.2).

  Definition api := BuildCall.direct runtime owned fmt args borrowed borrowed operation.
  Definition via_list := BuildCall.via_copy runtime owned fmt args borrowed borrowed operation.

  Lemma wp_format ks entry f vs x w :
    kinds x = ks -> Forall2 Vararg.denotes vs (args x) ->
    api ks entry -∗ fmt f x -∗ borrowed x -∗ runtime w None -∗
    WP build_call entry (f,vs) {{ v, fmt f x ∗ borrowed x ∗
      object_post runtime owned (operation x w) v }}.
  Proof.
    exact (wp_direct runtime owned fmt args borrowed borrowed operation ks entry f vs x w).
  Qed.

  Lemma wp_format_v project entry f p x w :
    via_list project entry -∗ fmt f x -∗ VaList.active project p (args x) -∗
    borrowed x -∗ runtime w None -∗
    WP cursor_call entry (f,p) {{ v, fmt f x ∗ VaList.active project p (args x) ∗
      borrowed x ∗ object_post runtime owned (operation x w) v }}.
  Proof.
    exact (wp_copy runtime owned fmt args borrowed borrowed operation project entry f p x w).
  Qed.

  (* The caller can invert the completed prefix to identify every
     callback result in the world in which it was read. *)
  Theorem wp_contents ks entry f vs x w :
    kinds x = ks -> Forall2 Vararg.denotes vs (args x) ->
    api ks entry -∗ fmt f x -∗ borrowed x -∗ runtime w None -∗
    WP build_call entry (f,vs) {{ v, fmt f x ∗ borrowed x ∗ ∃ out final,
      ⌜match out with
       | Returned y => ∃ s mid, completed (step m <$> (logical <$> x.2)) [] w s mid ∧
           string_view (strings m) final y s
       | Raised e => operation x w (Raised e) final
       end⌝ ∗ new_ref_result runtime owned out final v }}.
  Proof.
    iIntros (Hk Hv) "Hapi Hf Hin Hw".
    iPoseProof (wp_format ks entry f vs x w Hk Hv with "Hapi Hf Hin Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (out final Hrun) "Hr". iExists out,final. iFrame.
    iPureIntro. destruct out as [y|e]; last done. by apply built.
  Qed.
End Format.
