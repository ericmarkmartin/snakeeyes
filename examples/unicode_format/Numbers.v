From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Metadata Writer
  FormatNumber FormatSyntax FormatFields UnicodeFormat.
From SnakeEyes.CAPI Require Import Reference CString BuildInput FormatArgs UnicodeFormat.
From SnakeEyes.Examples.UnicodeFormat Require Import Code Proof.
Require SnakeEyes.CAPI.Vararg.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition template := ascii "%zd=%zu/%X/%i".
Definition fields {O : Type} i n bits code : input O :=
  (template, [Field ordinary (Number FormatSyntax.Size Signed i); Copy [61];
              Field ordinary (Number FormatSyntax.Size (Unsigned Decimal) n); Copy [47];
              Field ordinary (Number Standard (Unsigned UpperHex) bits); Copy [47];
              Field ordinary (Number Standard Signed code)]).
Definition chunks i n bits code :=
  [number ordinary Signed i; [61];
   number ordinary (Unsigned Decimal) n; [47];
   number ordinary (Unsigned UpperHex) bits; [47];
   number ordinary Signed code].

Example extremes :
  concat (chunks (-(2^63)) (2^64 - 1) (2^32 - 1) (-(2^31))) =
  ascii "-9223372036854775808=18446744073709551615/FFFFFFFF/-2147483648".
Proof. vm_compute. reflexivity. Qed.

Lemma parses {O} i n bits code :
  accepts (max_int ssize_t) template (fields (O:=O) i n bits code).2.
Proof. split; first done. repeat constructor; done. Qed.

Section Numbers.
  Context {W O E : Type}.
  Variable m : model W O loc E.

  Lemma result_contents i n bits code w y after :
    operation m (fields i n bits code) w (Returned y) after ->
    string_view (strings m) after y (concat (chunks i n bits code)).
  Proof.
    intros H. apply built in H as (content & mid & Hdone & Htext).
    have -> : concat (chunks i n bits code) = content.
    { symmetry. exact (copied (writer m) (chunks i n bits code) [] w content mid Hdone). }
    done.
  Qed.

  Context `{!refinedcG Σ}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver unicode owned : loc -> O -> iProp Σ.

  Theorem wp_numbers_contents client entry (f : format_arg) vi vn vb vc i n bits code w :
    val_to_Z vi i64 = Some i -> val_to_Z vn u64 = Some n ->
    val_to_Z vb u32 = Some bits -> val_to_Z vc i32 = Some code ->
    fntbl_entry client (impl_client_numbers entry) -∗
    api m runtime receiver unicode owned numbers entry -∗
    cstring_fraction f.1 f.2 template -∗ runtime w None -∗
    WP build_call client (f,[vi;vn;vb;vc]) {{ v,
      cstring_fraction f.1 f.2 template ∗ ∃ out after,
      ⌜operation m (fields i n bits code) w out after⌝ ∗
      ⌜∀ y, out = Returned y ->
         string_view (strings m) after y (concat (chunks i n bits code))⌝ ∗
      new_ref_result runtime owned out after v }}.
  Proof.
    iIntros (Hi Hn Hb Hc) "Hfn Hapi Hf Hw".
    iPoseProof (wp_numbers m runtime receiver unicode owned client entry with "Hfn Hapi") as "Hclient".
    iPoseProof (wp_format m runtime receiver unicode owned numbers client f [vi;vn;vb;vc]
      (fields i n bits code) w eq_refl with "Hclient [Hf] [] Hw") as "H".
    - repeat constructor; done.
    - iFrame. iPureIntro. apply parses.
    - rewrite /loans /fields /=. by repeat iSplit.
    - iApply (wp_wand with "H"). iIntros (v) "([_ $] & _ & H)".
      iDestruct "H" as (out after Hrun) "Hr". iExists out,after. iFrame.
      iSplit; first done. iPureIntro. intros y He. subst out. by apply result_contents in Hrun.
  Qed.
End Numbers.
