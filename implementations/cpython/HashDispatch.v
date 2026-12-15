From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Branch Stack.
From SnakeEyes.CPython Require Import Fields SizeDispatch Probe TruthOps
  HashCode HashFailure TypeDictionary.

Local Open Scope string_scope.

Record hash_env := HashEnv {
  hash_missing : loc;
  hash_prepare : loc;
  hash_get_type : loc;
  hash_ready : loc;
  hash_dict : dict_env
}.

Definition hash_body env :=
  impl_PyObject_Hash (hash_missing env) (hash_prepare env) (hash_get_type env) (hash_ready env).

Definition hash_slot_expr (b : loc) :=
  (use{PtrOp} ((use{PtrOp} (Val b)) at{struct__typeobject} "tp_hash"))%E.

Definition hash_blocks env := local_blocks (hash_body env) "v" "tp".

Local Ltac hash_jump :=
  iApply wps_goto; [by rewrite /hash_blocks /local_blocks lookup_fmap /=|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section Dispatch.
  Context `{!refinedcG Σ}.

  Definition hash_code api env : iProp Σ :=
    (fntbl_entry api (hash_body env) ∗ fntbl_entry (hash_get_type env) impl_Py_TYPE ∗
      fntbl_entry (hash_ready env) (impl__PyType_IsReady (type_get_dict (hash_dict env))) ∗
      dictionary_code (hash_dict env))%I.

  Definition hash_word t target :=
    ptr_field t struct__typeobject "tp_hash" (pointer target).

  Definition hash_path env p target (Φ : val -> iProp Σ) :=
    (WP call_ptr (default (hash_missing env) (fn_loc <$> target)) p {{ Φ }})%I.

  (* Successful initialization can change tp_hash. The new field may still
     be NULL, in which case CPython takes the same diagnostic path as for
     a ready type with an empty slot. *)
  Definition hash_initialized env p t (Φ : val -> iProp Σ) v : iProp Σ :=
    ((⌜val_to_Z v i32 = Some (-1)⌝ ∗ Φ (i2v (-1) ssize_t)) ∨
     (⌜val_to_Z v i32 = Some 0⌝ ∗ ∃ new, hash_word t new ∗
       (hash_word t new -∗ hash_path env p new Φ)))%I.

  Definition hash_paths env p t target (ready : bool) (Φ : val -> iProp Σ) : iProp Σ :=
    (if target is Some _ then hash_path env p target Φ
     else ready_fields (hash_dict env) t ready ∗
       (ready_fields (hash_dict env) t ready -∗
         if ready then hash_path env p None Φ
         else WP call_ptr (hash_prepare env) t {{ hash_initialized env p t Φ }}))%I.

  Lemma read_hash_slot b t target :
    has_layout_loc b void* ->
    ⊢ reads_ptr (b ↦ val_of_loc t ∗ hash_word t target) (hash_slot_expr b) (pointer target).
  Proof. intros Hb. iApply read_field; [by eexists|by iApply read_local]. Qed.

  Lemma wps_hash_probe Q Φ b t target join yes no :
    has_layout_loc b void* ->
    b ↦ val_of_loc t -∗ hash_word t target -∗
    (b ↦ val_of_loc t -∗ hash_word t target -∗
      WPs (if target is Some _ then yes else no) {{ Q, Φ }}) -∗
    WPs (if{IntOp i32, join}: nonnull (hash_slot_expr b) then yes else no) {{ Q, Φ }}.
  Proof.
    iIntros (Hb) "Hb Hhash Hnext". wps_bind.
    iPoseProof (read_hash_slot b t target Hb) as "#Hread".
    iPoseProof (flag_function _ _ target with "Hread") as "#Htest".
    iApply ("Htest" with "[$Hb $Hhash]"). iIntros (v Hv) "[Hb Hhash]".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv). destruct target; by iApply ("Hnext" with "Hb Hhash").
  Qed.

  Lemma wps_hash_invoke Q a b p t target (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> has_layout_loc b void* ->
    a ↦ val_of_loc p -∗ b ↦ val_of_loc t -∗ hash_word t (Some target) -∗
    (hash_word t (Some target) -∗ WP call_ptr (fn_loc target) p {{ Φ }}) -∗
    WPs Return (Call (hash_slot_expr b) [@{expr} use{PtrOp} (Val a)])
      {{ Q, local_post a b Φ }}.
  Proof.
    iIntros (Ha Hb) "Ha Hb Hhash Hnext". wps_bind. iApply wp_call_bind.
    iPoseProof (read_hash_slot b t (Some target) Hb) as "#Hread".
    iApply ("Hread" with "[$Hb $Hhash]"). iIntros "[Hb Hhash]". simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_wand with "(Hnext Hhash)"). iIntros (v) "Hpost". iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb". by iFrame.
  Qed.

  Lemma wps_hash_missing env a b p t (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> has_layout_loc b void* ->
    a ↦ val_of_loc p -∗ b ↦ val_of_loc t -∗ hash_path env p None Φ -∗
    WPs Goto "#2" {{ hash_blocks env a b, local_post a b Φ }}.
  Proof.
    iIntros (Ha Hb) "Ha Hb Hnext". hash_jump. wps_bind.
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_wand with "Hnext"). iIntros (v) "Hpost". iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb". by iFrame.
  Qed.

  Lemma wps_hash_retry env a b p t target (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> has_layout_loc b void* ->
    a ↦ val_of_loc p -∗ b ↦ val_of_loc t -∗ hash_word t target -∗
    (hash_word t target -∗ hash_path env p target Φ) -∗
    WPs Goto "#4" {{ hash_blocks env a b, local_post a b Φ }}.
  Proof.
    iIntros (Ha Hb) "Ha Hb Hhash Hnext". hash_jump.
    iApply (wps_hash_probe _ _ _ _ _ _ _ _ Hb with "Hb Hhash"). iIntros "Hb Hhash".
    destruct target as [f|].
    - hash_jump. by iApply (wps_hash_invoke with "Ha Hb Hhash Hnext").
    - hash_jump. by iApply (wps_hash_missing with "Ha Hb (Hnext Hhash)").
  Qed.

  Lemma wps_hash_prepare env a b p t (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> has_layout_loc b void* ->
    a ↦ val_of_loc p -∗ b ↦ val_of_loc t -∗
    WP call_ptr (hash_prepare env) t {{ hash_initialized env p t Φ }} -∗
    WPs Goto "#3" {{ hash_blocks env a b, local_post a b Φ }}.
  Proof.
    iIntros (Ha Hb) "Ha Hb Hnext". hash_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_call_pointer _ _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_wand with "Hnext"). iIntros (v) "[[%Hv Herror]|[%Hv Hnew]]".
    - iApply (wp_order _ _ _ (-1) 0 false); [done|done|]. iNext.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      hash_jump. wps_bind. iApply wp_hash_sentinel. iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb". by iFrame.
    - iApply (wp_order _ _ _ 0 0 false); [done|done|]. iNext.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      hash_jump. iDestruct "Hnew" as (new) "[Hhash Hcall]".
      by iApply (wps_hash_retry with "Ha Hb Hhash Hcall").
  Qed.

  Lemma wps_hash_empty env a b p t ready (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> has_layout_loc b void* ->
    fntbl_entry (hash_ready env) (impl__PyType_IsReady (type_get_dict (hash_dict env))) -∗
    dictionary_code (hash_dict env) -∗ a ↦ val_of_loc p -∗ b ↦ val_of_loc t -∗
    hash_paths env p t None ready Φ -∗
    WPs Goto "#1" {{ hash_blocks env a b, local_post a b Φ }}.
  Proof.
    iIntros (Ha Hb) "#Hready #Hdict Ha Hb [Hfields Hnext]".
    hash_jump. wps_bind. iApply wp_right_operand.
    iApply (wp_call_pointer _ _ _ _ Hb with "Hb"). iIntros "Hb".
    iPoseProof (read_type_ready _ _ t ready with "Hready Hdict") as "#Hread".
    iApply ("Hread" with "Hfields"). iIntros (v Hv) "Hfields".
    iApply (wp_int_eq _ _ _ 0 (bool_to_Z ready)); [done|done|]. iNext.
    destruct ready.
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. hash_jump.
      by iApply (wps_hash_missing with "Ha Hb (Hnext Hfields)").
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      by iApply (wps_hash_prepare with "Ha Hb (Hnext Hfields)").
  Qed.

  (* Return both field borrows before transferring control to another
     operation. The same rule handles existing, missing and unready types. *)
  Theorem wp_hash_dispatch api env p t target ready (Φ : val -> iProp Σ) :
    hash_code api env -∗ object_type p t -∗ hash_word t target -∗
    (object_type p t -∗ hash_word t target -∗ hash_paths env p t target ready Φ) -∗
    WP call_ptr api p {{ Φ }}.
  Proof.
    iIntros "(Hapi & #Hget & #Hready & #Hdict) Htype Hhash Hnext".
    iApply (wp_one_local "v" "tp" with "Hapi"); [done|done|done|].
    iIntros (a b Ha) "Ha Hb". hash_jump. wps_bind.
    iPoseProof (read_receiver_type _ a p t Ha with "Hget") as "#Hread".
    iApply ("Hread" with "[$Ha $Htype]"). iIntros "[Ha Htype]".
    iApply (wps_store _ _ _ PtrOp with "Hb"); first apply val_of_loc_n_length.
    iIntros (Hb) "Hb".
    iApply (wps_hash_probe _ _ _ _ _ _ _ _ Hb with "Hb Hhash"). iIntros "Hb Hhash".
    destruct target as [f|].
    - hash_jump. by iApply (wps_hash_invoke with "Ha Hb Hhash (Hnext Htype)").
    - hash_jump.
      by iApply (wps_hash_empty env _ _ _ _ ready with "Hready Hdict Ha Hb (Hnext Htype Hhash)").
  Qed.
End Dispatch.
