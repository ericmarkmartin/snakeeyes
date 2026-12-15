From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Number HashInteger.
From SnakeEyes.CAPI Require Import Unary Binary Branch CString Stack.
From SnakeEyes.CPython Require Import Fields SizeDispatch Probe SequenceCheck ProtocolCode
  BufferRequest HashFailure HashDispatch HashSlotFrame ReferenceTemps HashRemap HashCast.

Local Open Scope string_scope.

Definition hash_error_message := abstract_bytes "__hash__ method should return an integer".
Definition bad_hash_expr env :=
  Call (Val (hs_set_string env))
    [(use{PtrOp} (Val (HashFailure.hash_type_error (hs_diagnostic env))))%E; AddrOf (Val (hs_message env))].

Section Finish.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable domain : hash_domain (max_int ssize_t).
  Variable model : hash_validation W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable class : W -> E -> loc.
  Variable env : hash_symbols.

  Definition hash_result_access : iProp Σ :=
    (□ ∀ r obj w, owned r obj -∗ runtime w None -∗
      ∃ t flags, ⌜feature flags (1 ≪ 24) =
          (if hash_payload model w obj is Some _ then true else false)⌝ ∗
        object_type r t ∗ type_flags t flags ∗
        (object_type r t -∗ type_flags t flags -∗ owned r obj ∗ runtime w None))%I.

  Definition drop_hash_result : iProp Σ :=
    (□ ∀ r obj w, owned r obj -∗ runtime w None -∗
      WP call_ptr (hs_decref env) r {{ _,
        ∃ after, ⌜release_hash model obj None w after⌝ ∗ runtime after None }})%I.

  (* The noninteger diagnostic is emitted after releasing the result.
     The report therefore starts in the world left by any finalizer. *)
  Definition bad_hash_report : iProp Σ :=
    (□ ∀ w, runtime w None -∗
      ∃ q exc, ⌜has_layout_loc (HashFailure.hash_type_error (hs_diagnostic env)) void*⌝ ∗
        HashFailure.hash_type_error (hs_diagnostic env) ↦{q} val_of_loc exc ∗
        cstring (hs_message env) hash_error_message ∗
        (HashFailure.hash_type_error (hs_diagnostic env) ↦{q} val_of_loc exc -∗
          cstring (hs_message env) hash_error_message -∗
          WP call_pair (hs_set_string env) exc (hs_message env)
            {{ _, ∃ e after, ⌜HashInteger.hash_type_error model w e after⌝ ∗ runtime after (Some e) }}))%I.

  Definition finish_entries : iProp Σ :=
    (fntbl_entry (hash_get_type (hs_dispatch env)) impl_Py_TYPE ∗
     fntbl_entry (hs_feature env) impl_PyType_HasFeature ∗ hash_result_access ∗
     drop_hash_result ∗ bad_hash_report ∗ hash_cast_entries domain model runtime owned class env)%I.

  Definition finish_continuation obj w (Φ : val -> iProp Σ) : iProp Σ :=
    (∀ v out after, ⌜finish_hash domain model obj w out after⌝ -∗
       ⌜val_to_Z v ssize_t = Some (encode_result hash_Z (-1) out).1⌝ -∗
       runtime after (encode_result hash_Z (-1) out).2 -∗ Φ v)%I.

  Lemma wp_bad_hash_report w :
    bad_hash_report -∗ runtime w None -∗
    WP bad_hash_expr env {{ _, ∃ e after,
       ⌜HashInteger.hash_type_error model w e after⌝ ∗ runtime after (Some e) }}.
  Proof.
    iIntros "#Hreport Hw". iDestruct ("Hreport" with "Hw") as (q exc Hcell)
      "(Hcell & Hmessage & Hcall)".
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Hcell");
      [by right|apply val_to_of_loc|done|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Hcell". rewrite mem_cast_id_loc /AddrOf. iApply @wp_value.
    by iApply ("Hcall" with "Hcell Hmessage").
  Qed.

  Lemma wps_wrong_hash f r obj w Φ :
    has_layout_loc (hs_result f) void* -> hash_payload model w obj = None ->
    drop_hash_result -∗ bad_hash_report -∗ owned r obj -∗ runtime w None -∗
    slot_idle f -∗ hs_result f ↦ val_of_loc r -∗ hs_value f ↦|it_layout ssize_t| -∗
    finish_continuation obj w Φ -∗ WPs Goto "#11" {{ slot_blocks env f, slot_post f Φ }}.
  Proof.
    iIntros (Hr Hpayload) "#Hdrop #Hbad Howned Hw Hidle Hr Hh Hnext".
    hash_slot_jump.
    iApply (wps_release_local _ _ _ _ _ _ _ Hr with "Hr (Hdrop Howned Hw)").
    iIntros "Hr H". iDestruct "H" as (mid Hrelease) "Hw". wps_bind.
    iPoseProof (wp_bad_hash_report with "Hbad Hw") as "Hreport".
    iApply (wp_wand with "Hreport"). iIntros (v) "H". iDestruct "H" as (e after He) "Hw".
    iApply wps_exprs. iApply step_fupd_intro; first done. iModIntro.
    wps_bind. iApply wp_hash_sentinel. iApply wps_return. iFrame "Hidle Hr Hh".
    iApply ("Hnext" $! _ (Raised e) after with "[] [] Hw"); last done.
    iPureIntro. rewrite /finish_hash Hpayload. exists mid. split; first done. by exists e.
  Qed.

  Theorem wps_finish_slot f r obj w Φ :
    has_layout_loc (hs_result f) void* ->
    finish_entries -∗ owned r obj -∗ runtime w None -∗
    slot_idle f -∗ hs_result f ↦ val_of_loc r -∗ hs_value f ↦|it_layout ssize_t| -∗
    finish_continuation obj w Φ -∗ WPs Goto "#3" {{ slot_blocks env f, slot_post f Φ }}.
  Proof.
    iIntros (Hr) "(#Htype & #Hfeature & #Haccess & #Hdrop & #Hbad & #Hcast)
      Howned Hw Hidle Hr Hh Hnext".
    iDestruct ("Haccess" with "Howned Hw") as (t flags Hflags)
      "(Hobj & Hflags & Hclose)".
    hash_slot_jump. wps_bind. iApply wp_right_operand.
    iPoseProof (read_receiver_type _ _ r t Hr with "Htype") as "#Hread".
    iPoseProof (read_feature_bit _ _ _ _ flags 24 ltac:(done) ltac:(done)
      ltac:(done) with "Hfeature Hread") as "#Htest".
    iApply ("Htest" with "[$Hr $Hobj $Hflags]"). iIntros (u Hu) "[[Hr Hobj] Hflags]".
    iDestruct ("Hclose" with "Hobj Hflags") as "[Howned Hw]".
    iApply (wp_int_eq (i2v 0 i32) _ i32 0 _ _ ltac:(done) Hu). iNext.
    rewrite Hflags. destruct (hash_payload model w obj) as [n|] eqn:Hpayload.
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. hash_slot_jump.
      iApply (wps_hash_cast _ _ _ _ _ _ _ _ _ _ _ _ Hr Hpayload
        with "Hcast Howned Hw Hidle Hr Hh").
      iIntros (h mid Hstep) "Howned Hw".
      iApply (wp_wand with "(Hdrop Howned Hw)"). iIntros (ignored) "H".
      iDestruct "H" as (after Hrelease) "Hw". iIntros (v Hv).
      iApply ("Hnext" $! _ (Returned h) after with "[] [] Hw"); last done.
      iPureIntro. rewrite /finish_hash Hpayload. by exists mid.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      by iApply (wps_wrong_hash with "Hdrop Hbad Howned Hw Hidle Hr Hh Hnext").
  Qed.
End Finish.
