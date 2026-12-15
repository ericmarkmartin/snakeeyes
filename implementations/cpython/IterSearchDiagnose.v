From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Search IterSearch.
From SnakeEyes.CAPI Require Import Unary Binary Stack CString Status.
From SnakeEyes.CPython Require Import BufferRequest HashFailure IterSearchFrame SearchFrame.

Local Open Scope string_scope.

Definition not_iterable_bytes := abstract_bytes "argument of type '%.200s' is not iterable".

Section Diagnose.
  Context `{!refinedcG Σ} {W O S E : Type}.
  Variable protocol : search_protocol W O S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable env : scan_symbols.

  Definition scan_type_matches : iProp Σ :=
    (□ ∀ w e, runtime w (Some e) -∗
      ∃ q exc, ⌜has_layout_loc (sc_type_error env) void*⌝ ∗
        sc_type_error env ↦{q} val_of_loc exc ∗
        (sc_type_error env ↦{q} val_of_loc exc -∗
          WP call_ptr (sc_matches env) exc {{ v,
            ⌜val_to_Z v i32 = Some (bool_code (search_type_error protocol e))⌝ ∗
            runtime w (Some e) }}))%I.

  Definition scan_not_iterable : iProp Σ :=
    (□ ∀ p x w e, ⌜search_type_error protocol e = true⌝ -∗
      receiver p x -∗ runtime w (Some e) -∗
      cstring (sc_type_message env) not_iterable_bytes ∗
      (cstring (sc_type_message env) not_iterable_bytes -∗
        WP call_pair (sc_diagnose env) (sc_type_message env) p {{ _,
          receiver p x ∗ ∃ reason after, ⌜not_iterable protocol x e w reason after⌝ ∗
            runtime after (Some reason) }}))%I.

  Definition scan_diagnose_calls : iProp Σ := (scan_type_matches ∗ scan_not_iterable)%I.

  (* A matching TypeError is replaced, including any effects of dropping
     the original exception. All other failures propagate unchanged. *)
  Lemma wps_scan_diagnose mode f p x w e Φ :
    has_layout_loc (sc_seq f) void* ->
    scan_diagnose_calls -∗ receiver p x -∗ runtime w (Some e) -∗ sc_seq f ↦ val_of_loc p -∗
    (∀ reason after, ⌜diagnose_iter protocol x (Raised e) w (Raised reason) after⌝ -∗
      receiver p x -∗ runtime after (Some reason) -∗ sc_seq f ↦|void*| -∗ Φ (i2v (-1) i64)) -∗
    WPs Goto "#40" {{scan_blocks env mode f, Φ}}.
  Proof.
    iIntros (Ha) "[#Hmatch #Hreplace] Hp Hw Ha Hnext".
    iDestruct ("Hmatch" with "Hw") as (q exc Hcell) "[Hcell Hcall]".
    scan_jump mode. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Hcell");
      [by right|apply val_to_of_loc|done|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Hcell". rewrite mem_cast_id_loc.
    iApply (wp_wand with "(Hcall Hcell)"). iIntros (v) "[%Hv Hw]".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv).
    destruct (search_type_error protocol e) eqn:Htype.
    - scan_jump mode. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply @wp_value. iApply (wp_last_pointer _ _ _ Ha with "Ha"). iIntros "Ha".
      iDestruct ("Hreplace" with "[] Hp Hw") as "[Hmsg Hcall]"; first done.
      iApply (wp_wand with "(Hcall Hmsg)"). iIntros (unused) "[Hp Hafter]".
      iDestruct "Hafter" as (reason after He) "Hw".
      iApply wps_exprs. iApply step_fupd_intro; first done. iModIntro.
      scan_jump mode. wps_bind. iApply wp_hash_sentinel. iApply wps_return.
      iApply ("Hnext" with "[] Hp Hw Ha"). iPureIntro.
      by exists reason.
    - scan_jump mode. scan_jump mode. wps_bind. iApply wp_hash_sentinel. iApply wps_return.
      iApply ("Hnext" with "[] Hp Hw [Ha]").
      + done.
      + by iApply (forget_pointer with "Ha").
  Qed.
End Diagnose.
