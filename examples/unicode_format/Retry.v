From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace RetryOnce Text Metadata
  Calls FormatSyntax FormatFields UnicodeFormat FormatScenario.
From SnakeEyes.Iris Require Import ReuseInput.
From SnakeEyes.CAPI Require Import Forward Exception Reference BuildInput CString FormatArgs UnicodeFormat.
From SnakeEyes.Examples.UnicodeFormat Require Import Code Proof.
Require SnakeEyes.CAPI.VaList.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition pair_input (h : loc) : input obj :=
  (ascii "%R:%S", [Field ordinary (Show Repr (h,Receiver)); Copy [58];
                   Field ordinary (Show Str (h,Receiver))]).
Lemma parses h : accepts (max_int ssize_t) (pair_input h).1 (pair_input h).2.
Proof. split; first done. repeat constructor; done. Qed.

Section Callbacks.
  Context `{!refinedcG Σ}.
  Variable types : call_model world obj error.
  Variable address : loc -> text.
  Variable fail_write : bool.
  Variable runtime : world -> option error -> iProp Σ.
  Variable receiver unicode owned : loc -> obj -> iProp Σ.
  Variable project : VaList.projection Σ.
  Local Notation m := (FormatScenario.model types address fail_write).
  Local Notation arg := pair_input.
  Definition loan h := live_argument receiver h (Some Receiver).

  Lemma input_loans h :
    loans receiver unicode (arg h) ⊣⊢ loan h ∗ loan h.
  Proof. rewrite /loans /pair_input /=. by rewrite !left_id !right_id. Qed.

  (* The two arguments are physically identical. The first method
     raises after mutating the receiver. There is no call to str. *)
  Theorem wp_first_failure client entry (f : format_arg) h :
    fntbl_entry client (impl_client_pair entry) -∗
    api m runtime receiver unicode owned pair entry -∗
    cstring_fraction f.1 f.2 (ascii "%R:%S") -∗ loan h -∗ loan h -∗ runtime [] None -∗
    WP build_call client (f,[val_of_loc h;val_of_loc h]) {{ v,
      cstring_fraction f.1 f.2 (ascii "%R:%S") ∗ loan h ∗ loan h ∗
      ⌜val_to_loc v = Some NULL_loc⌝ ∗ runtime after_first (Some FormatScenario.Lookup) }}.
  Proof.
    iIntros "Hfn Hapi Hf Hx Hy Hw".
    iPoseProof (wp_pair m runtime receiver unicode owned client entry with "Hfn Hapi") as "Hclient".
    iPoseProof (wp_format m runtime receiver unicode owned pair client f [val_of_loc h;val_of_loc h]
      (arg h) [] eq_refl with "Hclient [Hf] [Hx Hy] Hw") as "H".
    - repeat constructor.
    - iFrame. iPureIntro. apply parses.
    - rewrite input_loans. by iFrame.
    - iApply (wp_wand with "H"). iIntros (v) "([_ $] & Hin & H)".
      iEval (rewrite input_loans) in "Hin". iDestruct "Hin" as "[$ $]".
      iDestruct "H" as (out final Hrun) "Hr".
      apply (FormatScenario.first types address fail_write) in Hrun as [-> ->]. iExact "Hr".
  Qed.

  (* The retry uses the same cursor. On success the final output is
     R:S. If appending R fails, the drop sees the pending exception and
     the second method is skipped on both attempts. *)
  Theorem wp_retry_exact client clear entry f p h :
    fntbl_entry client (impl_client_retry clear entry) -∗
    via_list m runtime receiver unicode owned project entry -∗
    clear_spec runtime dismiss clear -∗ owned_test owned wp_if_precond -∗
    inputs receiver unicode project f p (arg h) -∗ runtime [] None -∗
    WP cursor_call client (f,p) {{ v, inputs receiver unicode project f p (arg h) ∗
      if fail_write then
        ⌜val_to_loc v = Some NULL_loc⌝ ∗ runtime failed_copy (Some FormatScenario.Allocation)
      else
        ⌜string_view (strings m) success Joined (ascii "R:S")⌝ ∗
        optional_ref owned (Some Joined) v ∗ runtime success None }}.
  Proof.
    iIntros "Hfn Hapi Hclear Htest Hin Hw".
    iPoseProof (wp_retry m runtime receiver unicode owned dismiss project client clear entry
      f p (arg h) [] with "Hfn Hapi Hclear Htest Hin Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out final Hrun) "Hr".
    apply (retried types address fail_write) in Hrun as [-> ->].
    destruct fail_write; first iExact "Hr". iSplit; last iExact "Hr".
    iPureIntro. split; first done.
    change (valid_text [82;58;83]). repeat (constructor; [unfold codepoint; lia|]). constructor.
  Qed.
End Callbacks.
