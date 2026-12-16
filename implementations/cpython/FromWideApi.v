From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text WideText.
From SnakeEyes.Iris Require Import WideText.
From SnakeEyes.CAPI Require Import Indexed Reference ObjectCall WideText.
From SnakeEyes.CPython Require Import WcslenModel WideCharNul UnicodeResult
  FromWideWord FromWideScanFrame FromWideFrame FromWideEntry FromWideRequests.

Local Open Scope Z_scope.

Section API.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : wide_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Local Notation post := (object_post runtime owned).

  Definition fw_calls e links l r api :=
    (fntbl_entry api (fw_export e r) ∗ fntbl_entry (fw_max e) (fw_scanner e r) ∗
      fntbl_entry (fw_size e) wcslen_body ∗ fw_services model runtime owned e links l)%I.

  Lemma wp_fw_call e links l r api p v n input w :
    val_to_Z v i64 = Some n -> input_ok input n ->
    (r = WideCast -> Forall (λ c, 0 ≤ c) (default [] input)) ->
    fw_calls e links l r api -∗ source p n input -∗ runtime w None -∗
    WP call_index api p v {{ v, source p n input ∗ post (from_wide model input n w) v }}.
  Proof.
    iIntros (Hv Hok Hcast) "(Hfn & Hscan & Hstrlen & Hservices) Hsrc Hw".
    iPoseProof (wcslen_model with "Hstrlen") as "Hsize".
    iAssert (⌜match input with Some s =>
      has_layout_loc p (it_layout i32) ∧ Forall (λ c, c ∈ i32) s | None => True end⌝)%I
      as %Hsrc.
    { destruct input; last done. by iDestruct "Hsrc" as "[[_ $] _]". }
    have Hfit : Forall (readable r) (default [] input).
    { destruct input as [s|]; last done.
      apply List.Forall_forall. intros c Hin. split.
      - destruct Hsrc as [_ H]. by apply List.Forall_forall with (x := c) in H.
      - destruct r; last done. specialize (Hcast eq_refl).
        by apply List.Forall_forall with (x := c) in Hcast. }
    iApply (wp_from_entry _ _ _ _ _ _ _ _ Hv Hok Hfit with "Hfn Hscan Hsize Hsrc").
    rewrite /fw_input /from_wide. destruct input as [s|].
    - destruct Hsrc as [Hp Htyped].
      by iApply (fw_requested _ _ _ _ _ _ _ _ _ _ Hp Htyped with "Hservices Hw").
    - iDestruct "Hservices" as "(Hcached & _ & Hcache & _ & #Hbad & _)".
      destruct (n =? 0).
      + by iApply (wp_fw_empty with "Hcached Hcache Hw").
      + iApply (wp_wand with "(Hbad Hw)"). iIntros (r'). iApply fw_error_post.
  Qed.

  (* The source translation contains casts from wchar_t to Py_UCS4.
     The Caesium cast rule covers nonnegative signed units, including
     oversized units which trigger the ValueError path. *)
  Theorem wp_PyUnicode_FromWideChar e links l api p v n input w :
    val_to_Z v i64 = Some n -> input_ok input n ->
    Forall (λ c, 0 ≤ c) (default [] input) ->
    fw_calls e links l WideCast api -∗ source p n input -∗ runtime w None -∗
    WP call_index api p v {{ v, source p n input ∗ post (from_wide model input n w) v }}.
  Proof.
    intros Hv Hok Hnonneg. by apply wp_fw_call.
  Qed.

  (* The separately named unsigned-load specialization also handles
     negative wchar_t inputs. It meets the unrestricted API contract. *)
  Theorem wp_snakeeyes_from_wide_words e links l api :
    fw_calls e links l WideWord api -∗ from_api model runtime owned api.
  Proof.
    iIntros "#Hcalls". rewrite /from_api /from_spec -object_call_equiv.
    iIntros "!>" ([p v] [input n] w) "[[%Hv %Hok] Hsrc] Hw".
    iPoseProof (wp_fw_call e links l WideWord api p v n input w Hv Hok ltac:(discriminate)
      with "Hcalls Hsrc Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (x) "[$ $]". by iPureIntro.
  Qed.
End API.
