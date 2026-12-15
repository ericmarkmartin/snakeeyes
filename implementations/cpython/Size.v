From Stdlib Require Import Strings.Ascii Strings.String.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Length.
From SnakeEyes.Iris Require Import Contract Size.
From SnakeEyes.CAPI Require Import Unary Binary CString Size.
From SnakeEyes.CPython Require Import SizeCode SizeDispatch.
From SnakeEyes.Examples.Length Require Import Proof.

Local Open Scope string_scope.

Definition diagnostic_text d : string :=
  match d with
  | NoLength => "object of type '%.200s' has no len()"
  | NotSequence => "%.200s is not a sequence"
  | NotMapping => "%.200s is not a mapping"
  end.

Definition diagnostic_bytes d : list Z :=
  (λ c, Z.of_N (Ascii.N_of_ascii c)) <$> String.list_ascii_of_string (diagnostic_text d).

Definition alias_body protocol :=
  match protocol with
  | ObjectSize => impl_PyObject_Length
  | SequenceSize => impl_PySequence_Length
  | MappingSize => impl_PyMapping_Length
  end.

Section Size.
  Context `{!refinedcG Σ}.
  Context {W O Slot E : Type}.
  Variable slots : suite -> W -> O -> option Slot.
  Variable code : Slot -> addr.
  Variable fail : diagnostic -> O -> W -> E -> W -> Prop.
  Local Notation result := (api_result (length_value (max_int ssize_t)) E).
  Variable invoke : Slot -> O -> W -> result -> W -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Definition lookup protocol w o :=
    select_length protocol (slots SeqMethods w o) (slots MapMethods w o).

  Definition missing protocol o w :=
    match protocol with
    | ObjectSize => fail NoLength o w
    | SequenceSize => fail (issue SeqMethods (slots MapMethods w o)) o w
    | MappingSize => fail (issue MapMethods (slots SeqMethods w o)) o w
    end.

  (* The heap exposes the object header, method table and length slot
     for the duration of a read. The caller recovers the full state before
     invoking the slot, including when the slot can reenter the runtime. *)
  Definition method_tables : iProp Σ :=
    (□ ∀ k p o w, receiver p o -∗ runtime w None -∗
      method_access k p (code <$> slots k w o) (receiver p o ∗ runtime w None))%I.

  Definition length_slots : iProp Σ :=
    (□ ∀ k s, selected_spec runtime receiver (slots k) (Some s) (invoke s)
      (size_binding (fn_loc (code s))))%I.

  (* A diagnostic name in the generated function refers to a particular
     NUL-terminated string stored in the interpreter's memory. *)
  Definition format_literal q d : iProp Σ :=
    (□ ∀ w err, runtime w err -∗
      cstring q (diagnostic_bytes d) ∗ (cstring q (diagnostic_bytes d) -∗ runtime w err))%I.

  Definition type_error_spec f : iProp Σ :=
    (□ ∀ q d p o w, format_literal q d -∗ receiver p o -∗ runtime w None -∗
      WP call_pair f q p {{ v, ⌜val_to_loc v = Some NULL_loc⌝ ∗
        ∃ e after, ⌜fail d o w e after⌝ ∗ receiver p o ∗ runtime after (Some e) }})%I.

  Definition dependencies env : iProp Σ :=
    (method_tables ∗ length_slots ∗ fntbl_entry (py_type env) SizeCode.impl_Py_TYPE ∗
     (□ ∀ d, format_literal (message env d) d) ∗ type_error_spec (type_error env))%I.

  Local Definition post protocol p o w v : iProp Σ :=
    (∃ out, ⌜size_encoding v out⌝ ∗
      unary_post runtime receiver (length_call (max_int ssize_t) (lookup protocol)
        (missing protocol) invoke) p o w out)%I.

  Local Lemma wp_selected protocol k s p o w :
    slots k w o = Some s -> lookup protocol w o = Some s ->
    length_slots -∗ receiver p o -∗ runtime w None -∗
    WP call_ptr (fn_loc (code s)) p {{ length_return (post protocol p o w) }}.
  Proof.
    iIntros (Hs Hlookup) "#Hslots Hp Hw".
    iPoseProof ("Hslots" $! k s with "[] Hp Hw") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (out Hv after Hout) "[Hp Hw]".
    iSplit. { iPureIntro. eexists. exact Hv. }
    iExists out. iSplit; first done. iExists after. iFrame.
    iPureIntro. eapply Dispatch; eassumption.
  Qed.

  Local Lemma wp_missing env k p o w :
    slots k w o = None ->
    dependencies env -∗ receiver p o -∗ runtime w None -∗
    fallback (protocol_of k) env p (post (protocol_of k) p o w).
  Proof.
    iIntros (Hnone) "(#Htables & _ & #Htype & #Hliterals & #Herror) Hp Hw".
    iPoseProof ("Htables" $! (other_suite k) with "Hp Hw") as "Hview".
    iApply (protocol_fallback with "Htype Hview"). iIntros "[Hp Hw]".
    set d := issue k (code <$> slots (other_suite k) w o).
    iPoseProof ("Herror" $! (message env d) d with "[] Hp Hw") as "Hcall".
    { iApply "Hliterals". }
    iApply (wp_wand with "Hcall"). iIntros (v) "[_ H]".
    iDestruct "H" as (e after He) "[Hp Hw]".
    iExists (Raised e). iSplit; first done. iExists after. iFrame.
    iPureIntro. eapply Missing.
    - by destruct k.
    - unfold d in He. destruct k; simpl in *.
      + by destruct (slots MapMethods w o).
      + by destruct (slots SeqMethods w o).
  Qed.

  (* The sequence and mapping entry points differ in which table they
     probe first, and which diagnostic they use when only the other exists. *)
  Lemma wp_protocol_body k env api :
    dependencies env -∗ fntbl_entry api (size_body (protocol_of k) env) -∗
    generic_size_spec (max_int ssize_t) (lookup (protocol_of k)) (missing (protocol_of k))
      invoke runtime receiver (size_binding api).
  Proof.
    iIntros "#Hdeps #Hfn !>" (p o w) "Hp Hw".
    iPoseProof "Hdeps" as "(#Htables & #Hslots & #Htype & _)".
    iPoseProof ("Htables" $! (first_suite (protocol_of k)) with "Hp Hw") as "Hview".
    iApply (wp_size_dispatch _ _ _ _ _ _ (post (protocol_of k) p o w) with "Htype Hfn Hview").
    iIntros "[Hp Hw]". have -> : first_suite (protocol_of k) = k by destruct k; done.
    destruct (slots k w o) as [s|] eqn:Hs.
    - iApply (wp_selected _ k s with "Hslots Hp Hw"); first done. by destruct k.
    - by iApply (wp_missing with "Hdeps Hp Hw").
  Qed.

  Local Lemma mapping_post p o w v :
    slots SeqMethods w o = None ->
    post MappingSize p o w v -∗ post ObjectSize p o w v.
  Proof.
    iIntros (Hseq) "H". iDestruct "H" as (out Hv after Hcall) "[Hp Hw]".
    iExists out. iSplit; first done. iExists after. iFrame.
    iPureIntro. destruct Hcall as [e after Hnone Herr|s out after Hs Hout].
    - apply Missing.
      + by rewrite /lookup /= Hseq.
      + by rewrite /missing Hseq in Herr.
    - eapply Dispatch; last exact Hout. by rewrite /lookup /= Hseq.
  Qed.

  Lemma wp_PyObject_Size env api :
    dependencies env -∗ fntbl_entry api (size_body ObjectSize env) -∗
    fntbl_entry (mapping_size env) (size_body MappingSize env) -∗
    generic_size_spec (max_int ssize_t) (lookup ObjectSize) (missing ObjectSize)
      invoke runtime receiver (size_binding api).
  Proof.
    iIntros "#Hdeps #Hfn #Hmapping !>" (p o w) "Hp Hw".
    iPoseProof "Hdeps" as "(#Htables & #Hslots & #Htype & _)".
    iPoseProof ("Htables" $! SeqMethods with "Hp Hw") as "Hview".
    iApply (wp_size_dispatch _ _ _ _ _ _ (post ObjectSize p o w) with "Htype Hfn Hview").
    iIntros "[Hp Hw]". destruct (slots SeqMethods w o) as [s|] eqn:Hs.
    - iApply (wp_selected _ SeqMethods s with "Hslots Hp Hw"); first done.
      by rewrite /lookup /= Hs.
    - iApply object_fallback.
      iPoseProof (wp_protocol_body MapMethods env (mapping_size env)
        with "Hdeps Hmapping") as "#Hsize".
      iApply (wp_wand with "(Hsize Hp Hw)"). iIntros (v) "Hv".
      by iApply (mapping_post with "Hv").
  Qed.

  Lemma wp_length_alias protocol entry api p (Φ : val -> iProp Σ) :
    fntbl_entry entry (alias_body protocol api) -∗
    WP call_ptr api p {{ Φ }} -∗ WP call_ptr entry p {{ Φ }}.
  Proof.
    iIntros "Hfn Hapi". destruct protocol.
    all: iApply (wp_unary with "Hfn"); iIntros (a Q Ha) "Ha".
    all: rewrite /subst_stmt /subst_l /subst /=; wps_bind;
      iApply wp_call_bind; iApply @wp_value; simpl.
    all: iApply (wp_deref with "Ha");
      [by right|apply val_to_of_loc|exact Ha|apply val_of_loc_n_length|].
    all: iNext; iIntros (st) "Ha"; rewrite mem_cast_id_loc;
      iApply (wp_wand with "Hapi"); iIntros (v) "HΦ"; iApply wps_return.
    all: iFrame "HΦ"; iExists (val_of_loc p); iFrame; eauto using val_of_loc_n_length.
  Qed.

  Definition exports protocol (alias : bool) env api entry : iProp Σ :=
    (fntbl_entry api (size_body protocol env) ∗
     (if protocol is ObjectSize then
        fntbl_entry (mapping_size env) (size_body MappingSize env) else emp) ∗
     (if alias then fntbl_entry entry (alias_body protocol api) else ⌜entry = api⌝))%I.

  Theorem wp_size_export protocol alias env api entry :
    dependencies env -∗ exports protocol alias env api entry -∗
    size_spec (lookup protocol) (missing protocol) invoke runtime receiver entry.
  Proof.
    iIntros "#Hdeps (#Hfn & Hmap & Halias)".
    iAssert (generic_size_spec (max_int ssize_t) (lookup protocol) (missing protocol)
      invoke runtime receiver (size_binding api)) with "[Hmap]" as "#Hapi".
    { destruct protocol.
      - iApply (wp_PyObject_Size with "Hdeps Hfn Hmap").
      - iApply (wp_protocol_body SeqMethods with "Hdeps Hfn").
      - iApply (wp_protocol_body MapMethods with "Hdeps Hfn"). }
    rewrite size_spec_equiv. destruct alias; last by iDestruct "Halias" as %->.
    iDestruct "Halias" as "#Halias". iIntros "!>" (p o w) "Hp Hw".
    iApply (wp_length_alias with "Halias"). iApply ("Hapi" with "Hp Hw").
  Qed.

  Corollary wp_linked_length protocol alias env api entry client :
    dependencies env -∗ exports protocol alias env api entry -∗
    fntbl_entry client (Proof.length_client protocol alias entry) -∗
    size_spec (lookup protocol) (missing protocol) invoke runtime receiver client.
  Proof.
    iIntros "Hdeps Hexports #Hclient".
    iPoseProof (wp_size_export with "Hdeps Hexports") as "#Hapi".
    iIntros "!>" (p o w) "Hp Hw".
    iApply (wp_protocol_size _ _ missing with "Hclient Hapi Hp Hw").
  Qed.
End Size.

(* End-to-end examples with no assumed C function contracts. The callback
   is the generated box_length from examples/length/length.c. *)
Section Box.
  Context `{!refinedcG Σ}.

  Local Lemma expose_method k p t table target :
    method_view k p t table target -∗
    method_access k p target (method_view k p t table target).
  Proof. iIntros "H". iExists t, table. iFrame. eauto. Qed.

  Theorem wp_linked_box client api env fn p t table :
    fntbl_entry client (Code.impl_client_length api) -∗
    fntbl_entry api (size_body ObjectSize env) -∗
    fntbl_entry (py_type env) SizeCode.impl_Py_TYPE -∗
    fntbl_entry (fn_loc fn) Code.impl_box_length -∗
    method_view SeqMethods p t table (Some fn) -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v ssize_t = Some 7⌝ ∗
       method_view SeqMethods p t table (Some fn) }}.
  Proof.
    iIntros "Hclient Hsize Htype Hbox Hview".
    iApply (wp_client_length with "Hclient").
    iPoseProof (expose_method with "Hview") as "Haccess".
    iApply (wp_size_dispatch with "Htype Hsize Haccess").
    iIntros "Hview". iApply (wp_box_length with "Hbox"). iFrame.
    iSplit; last done. iPureIntro. by exists 7.
  Qed.

  (* The first probe fails. PyMapping_Size rereads the same ob_type field,
     then invokes the mapping callback. *)
  Theorem wp_linked_mapping_box client api env fn p t sq mp :
    fntbl_entry client (Code.impl_client_length api) -∗
    fntbl_entry api (size_body ObjectSize env) -∗
    fntbl_entry (mapping_size env) (size_body MappingSize env) -∗
    fntbl_entry (py_type env) SizeCode.impl_Py_TYPE -∗
    fntbl_entry (fn_loc fn) Code.impl_box_length -∗
    method_view SeqMethods p t sq None -∗ methods MapMethods t mp -∗
    method MapMethods mp (Some fn) -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v ssize_t = Some 7⌝ ∗
      method_view SeqMethods p t sq None ∗ methods MapMethods t mp ∗
      method MapMethods mp (Some fn) }}.
  Proof.
    iIntros "Hclient Hsize Hmapping #Htype Hbox Hview Hmp Hslot".
    iApply (wp_client_length with "Hclient").
    iPoseProof (expose_method with "Hview") as "Haccess".
    iApply (wp_size_dispatch with "Htype Hsize Haccess").
    iIntros "[Hobj Hsq]". iApply object_fallback.
    iPoseProof (expose_method MapMethods p t mp (Some fn) with "[$Hobj $Hmp $Hslot]") as "Hview".
    iApply (wp_size_dispatch with "Htype Hmapping Hview").
    iIntros "(Hobj & Hmp & Hslot)". iApply (wp_box_length with "Hbox").
    iFrame. iSplit; last done. iPureIntro. by exists 7.
  Qed.
End Box.
