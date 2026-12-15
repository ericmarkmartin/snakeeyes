From Stdlib Require Import Strings.Ascii Strings.String.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed.
From SnakeEyes.CAPI Require Import Binary CString.
From SnakeEyes.CPython Require Import Fields IndexedCode.

Local Open Scope string_scope.

Record index_symbols := {
  idx_type : loc;
  idx_feature : loc;
  idx_size : loc;
  idx_valid : loc;
  idx_error_cell : loc;
  idx_exception : loc;
  idx_tuple_message : loc;
  idx_runtime : loc;
  idx_set_string : loc;
  idx_set_object : loc;
  idx_retain : loc;
  idx_get_ref : loc;
  idx_bad_call : loc;
  idx_tuple_file : loc;
  idx_list_file : loc;
  idx_type_error_cell : loc;
  idx_type_message : loc;
}.

Definition borrow_body kind env :=
  match kind with
  | ListPayload => impl_PyList_GetItem (idx_error_cell env) (idx_runtime env)
      (idx_list_file env) (idx_set_object env) (idx_feature env) (idx_size env)
      (idx_type env) (idx_bad_call env) (idx_valid env)
  | TuplePayload => impl_PyTuple_GetItem (idx_error_cell env) (idx_tuple_file env)
      (idx_tuple_message env) (idx_set_string env) (idx_feature env)
      (idx_size env) (idx_type env) (idx_bad_call env)
  end.

Definition strong_body env :=
  impl_PyList_GetItemRef (idx_error_cell env) (idx_type_error_cell env) (idx_runtime env)
    (idx_type_message env) (idx_set_object env) (idx_set_string env)
    (idx_feature env) (idx_type env) (idx_get_ref env).

Definition list_ref_body env :=
  impl_list_get_item_ref (idx_size env) (idx_retain env) (idx_valid env).

Definition tuple_message_bytes : list Z :=
  (λ c, Z.of_N (Ascii.N_of_ascii c)) <$>
    String.list_ascii_of_string "tuple index out of range".

Definition list_message_expr (r : loc) :=
  (((((((Val r at{struct_runtime} "static_objects")
    at{struct_statics} "singletons") at{struct_singletons} "strings")
    at{struct_strings} "literals") at{struct_literals} "_py_list_err")
    at{struct_list_error} "_ascii") at{struct_literal_ascii} "ob_base")%E.

Definition list_message_addr (r : loc) :=
  ((((((r at{struct_runtime}ₗ "static_objects")
    at{struct_statics}ₗ "singletons") at{struct_singletons}ₗ "strings")
    at{struct_strings}ₗ "literals") at{struct_literals}ₗ "_py_list_err")
    at{struct_list_error}ₗ "_ascii") at{struct_literal_ascii}ₗ "ob_base".

Definition message_expr kind env : expr :=
  match kind with
  | ListPayload => list_message_expr (idx_runtime env)
  | TuplePayload => Val (idx_tuple_message env)
  end.

Definition message_addr kind env :=
  match kind with
  | ListPayload => list_message_addr (idx_runtime env)
  | TuplePayload => idx_tuple_message env
  end.

Definition error_setter kind :=
  match kind with ListPayload => idx_set_object | TuplePayload => idx_set_string end.

Definition set_index_error kind env :=
  Call (Val (error_setter kind env))
    [(use{PtrOp} (Val (idx_error_cell env)))%E; AddrOf (message_expr kind env)].

Section NestedAddress.
  Context `{!refinedcG Σ}.

  (* Every selected field fits in its parent. In particular a single
     allocation bound for _PyRuntime justifies all seven selections. *)
  Lemma subobject_bound p sl field (ly : layout) :
    (∃ i, index_of (sl_members sl) field = Some i /\
      sl_members sl !! i = Some (Some field, ly)) ->
    loc_in_bounds p (ly_size sl) -∗ loc_in_bounds (p at{sl}ₗ field) (ly_size ly).
  Proof.
    intros [i [Hi Hfield]].
    have Hsize := offset_of_idx_le_size sl (S i).
    have Hlookup : (ly_size <$> (sl_members sl).*2) !! i = Some (ly_size ly).
    { by rewrite !list_lookup_fmap Hfield. }
    rewrite /offset_of_idx (take_S_r _ _ _ Hlookup) sum_list_with_app /= in Hsize.
    iIntros "Hp". rewrite /GetMemberLoc /offset_of Hi /=.
    iApply (loc_in_bounds_offset with "Hp"); first done.
    all: destruct p; simpl; rewrite /offset_of_idx; lia.
  Qed.

  Definition subobject e p (ly : layout) : iProp Σ :=
    (□ ∀ Φ : val -> iProp Σ,
      (loc_in_bounds p (ly_size ly) -∗ Φ (val_of_loc p)) -∗ WP e {{ Φ }})%I.

  Lemma read_subobject e p sl field ly :
    (∃ i, index_of (sl_members sl) field = Some i /\
      sl_members sl !! i = Some (Some field, ly)) ->
    subobject e p sl -∗ subobject (e at{sl} field)%E (p at{sl}ₗ field) ly.
  Proof.
    intros Hfield. iIntros "#He !>" (Φ) "HΦ".
    wp_bind. iApply "He". iIntros "#Hp".
    iApply (wp_get_member with "Hp"); [apply val_to_of_loc|by destruct Hfield as (i & ? & ?); exists i|].
    iNext. iApply "HΦ". by iApply (subobject_bound with "Hp").
  Qed.

  Lemma read_list_message r :
    loc_in_bounds r (ly_size struct_runtime) -∗
    subobject (list_message_expr r) (list_message_addr r) struct__object.
  Proof.
    iIntros "#Hr". rewrite /list_message_expr /list_message_addr.
    do 7 (iApply read_subobject; first by eexists).
    iIntros "!>" (Φ) "HΦ". iApply @wp_value. by iApply "HΦ".
  Qed.
End NestedAddress.

Section Error.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : array_model W O E.
  Variable runtime : W -> option E -> iProp Σ.

  Definition index_diagnostic kind env : iProp Σ :=
    match kind with
    | ListPayload => loc_in_bounds (idx_runtime env) (ly_size struct_runtime)
    | TuplePayload => cstring (idx_tuple_message env) tuple_message_bytes
    end.

  Definition index_globals kind env : iProp Σ :=
    (□ ∀ w, runtime w None -∗
      ⌜has_layout_loc (idx_error_cell env) void*⌝ ∗
      ∃ q, idx_error_cell env ↦{q} val_of_loc (idx_exception env) ∗
        index_diagnostic kind env ∗
        (idx_error_cell env ↦{q} val_of_loc (idx_exception env) -∗
          index_diagnostic kind env -∗ runtime w None))%I.

  Definition raised_index w : iProp Σ :=
    (∃ e after, ⌜index_failure model OutOfBounds w e after⌝ ∗ runtime after (Some e))%I.

  (* The remaining external call has fixed exception and diagnostic
     arguments. For lists its second argument points into _PyRuntime. *)
  Definition index_setter kind env : iProp Σ :=
    (□ ∀ w, runtime w None -∗
      WP call_pair (error_setter kind env) (idx_exception env) (message_addr kind env)
        {{ _, raised_index w }})%I.

  Lemma read_message kind env :
    ⊢ reads_ptr (index_diagnostic kind env) (AddrOf (message_expr kind env))
        (message_addr kind env).
  Proof.
    destruct kind; iIntros "!>" (Φ) "Hm HΦ".
    - iPoseProof (read_list_message with "Hm") as "#Haddr".
      iApply "Haddr". iIntros "_". by iApply "HΦ".
    - rewrite /AddrOf /message_expr. iApply @wp_value. by iApply "HΦ".
  Qed.

  Lemma wp_index_error kind env w :
    index_globals kind env -∗ index_setter kind env -∗ runtime w None -∗
    WP set_index_error kind env {{ _, raised_index w }}.
  Proof.
    iIntros "#Hglobals #Hset Hw".
    iDestruct ("Hglobals" with "Hw") as "[%Hlayout Hres]".
    iDestruct "Hres" as (q) "(Hcell & Hmsg & Hclose)".
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Hcell");
      [by right|apply val_to_of_loc|done|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Hcell". rewrite mem_cast_id_loc.
    iPoseProof (read_message kind env) as "#Hread".
    iApply ("Hread" with "Hmsg"). iIntros "Hmsg".
    by iApply ("Hset" with "(Hclose Hcell Hmsg)").
  Qed.

  Lemma wps_index_error kind env w blocks (Φ : val -> iProp Σ) :
    index_globals kind env -∗ index_setter kind env -∗ runtime w None -∗
    (raised_index w -∗ Φ (val_of_loc NULL_loc)) -∗
    WPs (expr: set_index_error kind env; Return (Val NULL_loc)) {{ blocks, Φ }}.
  Proof.
    iIntros "#Hglobals #Hsetter Hw HΦ". wps_bind.
    iPoseProof (wp_index_error kind env w with "Hglobals Hsetter Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "Herr".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    iApply wps_return. by iApply "HΦ".
  Qed.
End Error.
