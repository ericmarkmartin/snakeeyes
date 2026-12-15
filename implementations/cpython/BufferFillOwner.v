From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Errors BufferAccess.
From SnakeEyes.CAPI Require Import Unary Binary CString Reference Errors BufferAccess.
From SnakeEyes.CPython Require Import ReferenceCode ReferenceWrappers Retain BufferRequest BufferFillFrame.

Local Open Scope string_scope.

Definition shareable_string `{!refinedcG Σ} p bytes : iProp Σ :=
  (∃ q, cstring_fraction p q bytes)%I.

Definition readonly_text := abstract_bytes "Object is not writable.".

Section Dependencies.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.

  Definition owner_clone (helper : loc) : iProp Σ :=
    (□ ∀ h obj w, live_argument receiver h obj -∗ runtime w None -∗
      WP call_ptr helper h {{ v, ⌜v = val_of_loc h⌝ ∗ live_argument receiver h obj ∗
        live_argument owned h obj ∗ runtime w None }})%I.

  Lemma clone_counts helper xinc inc :
    fntbl_entry helper (impl__Py_XNewRef xinc) -∗
    fntbl_entry xinc (impl_Py_XINCREF inc) -∗ fntbl_entry inc impl_Py_INCREF -∗
    argument_counts runtime receiver owned -∗ owner_clone helper.
  Proof.
    iIntros "#Hhelper #Hxinc #Hinc #Hcounts !>" (h obj w) "Hobj Hw".
    iApply (wp_reference_inline _ _ _ _ _ (val_to_of_loc h) with "Hhelper").
    iApply (wp_Py_XINCREF _ _ _ _ _ (val_to_of_loc h) with "Hxinc Hinc").
    destruct obj as [x|].
    - iDestruct "Hobj" as "[%Hnz Hobj]". rewrite decide_False; last by intros ->.
      iApply (can_retain_mono with "(Hcounts [] Hobj Hw)"); first done.
      iIntros "(Hobj & Howned & Hw)". by iFrame.
    - iDestruct "Hobj" as %->. rewrite decide_True; last done. by iFrame.
  Qed.

  Variable format : loc -> list Z -> iProp Σ.

  Definition byte_format (p : loc) : iProp Σ :=
    (□ ∀ w, runtime w None -∗ ⌜p.2 <> 0⌝ ∗ format p [66%Z] ∗ runtime w None)%I.

  Variable error : W -> E -> W -> Prop.

  Definition readonly_spec env : iProp Σ :=
    (□ ∀ w, runtime w None -∗ ∃ q exc, ⌜has_layout_loc (fill_error_cell env) void*⌝ ∗
       fill_error_cell env ↦{q} val_of_loc exc ∗ cstring (fill_write_message env) readonly_text ∗
       (fill_error_cell env ↦{q} val_of_loc exc -∗ cstring (fill_write_message env) readonly_text -∗
         WP call_pair (fill_set_error env) exc (fill_write_message env)
           {{ _, raised_post runtime (error w) }}))%I.

  Lemma wp_readonly env w :
    readonly_spec env -∗ runtime w None -∗
    WP Call (Val (fill_set_error env)) [(use{PtrOp} (Val (fill_error_cell env)))%E;
        AddrOf (Val (fill_write_message env))] {{ _, raised_post runtime (error w) }}.
  Proof.
    iIntros "#Hset Hw". iDestruct ("Hset" with "Hw") as
      (q exc Hcell) "(Hcell & Hmsg & Hcall)".
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Hcell");
      [by right|apply val_to_of_loc|done|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Hcell". rewrite mem_cast_id_loc /AddrOf. iApply @wp_value.
    by iApply ("Hcall" with "Hcell Hmsg").
  Qed.
End Dependencies.

Section Format.
  Context `{!refinedcG Σ} {W E : Type}.
  Variable rest : W -> option E -> iProp Σ.

  Definition format_runtime p w err : iProp Σ :=
    (shareable_string p [66%Z] ∗ rest w err)%I.

  Lemma shared_byte_format p : ⊢ byte_format (format_runtime p) shareable_string p.
  Proof.
    iIntros "!>" (w) "[Hstr Hw]". iDestruct "Hstr" as (q bytes Hbytes) "Hstr".
    iDestruct "Hstr" as "[H1 H2]". iSplit; first by iPureIntro; apply Hbytes.
    iFrame "Hw". iSplitL "H1"; iExists _, bytes; by iFrame.
  Qed.
End Format.
