From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Length Truth.
From SnakeEyes.Iris Require Import Contract Truth.
From SnakeEyes.CAPI Require Import Unary Branch Size Truth.
From SnakeEyes.CPython Require Import Fields SizeDispatch TruthCode TruthOps.

Local Open Scope string_scope.

Definition normalized n := if bool_decide (n > 0) then 1 else n.

Definition truth_number {E} (out : api_result bool E) :=
  (encode_result (truth_int IsTrue) (-1) out).1.

Definition length_number {E} (out : api_result (length_value (max_int ssize_t)) E) :=
  (encode_result length_Z (-1) out).1.

Lemma normalized_bool {E} (out : api_result bool E) :
  truth_number out ∈ ssize_t /\ -1 <= truth_number out /\
  normalized (truth_number out) = truth_number out.
Proof. destruct out as [[|]|e]; done. Qed.

Lemma normalized_length {E} (out : api_result (length_value (max_int ssize_t)) E) :
  -1 <= length_number out /\ normalized (length_number out) = truth_number (length_truth out).
Proof.
  destruct out as [n|e]; last done.
  have Hn : 0 <= length_Z n by apply length_nonnegative.
  rewrite /length_number /normalized /truth_number /length_truth /truth_int /=.
  split; first lia. case_bool_decide.
  - have -> : Z.eqb (length_Z n) 0 = false by apply Z.eqb_neq; lia. done.
  - have -> : length_Z n = 0 by lia. done.
Qed.

Section Normalize.
  Context `{!refinedcG Σ}.

  (* CPython narrows the temporary only after excluding positive
     lengths. Even a length greater than INT_MAX fits the true branch. *)
  Definition normalize_expr (res : loc) : expr :=
    IfE (IntOp i32)
      (BinOp (GtOp i32) (IntOp ssize_t) (IntOp ssize_t)
         (use{IntOp ssize_t} (Val res))%E (UnOp (CastOp (IntOp ssize_t)) (IntOp i32) (i2v 0 i32)))
      (i2v 1 i32)
      (UnOp (CastOp (IntOp i32)) (IntOp ssize_t) (use{IntOp ssize_t} (Val res))%E).

  Lemma wp_normalize res v n (Φ : val -> iProp Σ) :
    has_layout_loc res (it_layout ssize_t) ->
    val_to_Z v ssize_t = Some n -> -1 <= n ->
    res ↦ v -∗
    (∀ r, ⌜val_to_Z r i32 = Some (normalized n)⌝ -∗ res ↦ v -∗ Φ r) -∗
    WP normalize_expr res {{ Φ }}.
  Proof.
    iIntros (Hres Hv Hn) "Hres HΦ". have Hlayout := val_to_Z_length _ _ _ Hv.
    rewrite /normalize_expr. wp_bind.
    iApply (wp_deref with "Hres"); [by right|apply val_to_of_loc|exact Hres|done|].
    iNext. iIntros (st) "Hres". rewrite (mem_cast_id_int _ _ _ Hv).
    wp_bind. iApply (wp_cast_int _ _ (i2v 0 ssize_t) 0); [done|done|]. iNext.
    wp_bind. iApply (wp_order _ _ _ n 0 true); [done|done|]. iNext.
    iApply wp_if_int; first apply i2v_bool_Some.
    rewrite /normalized. destruct (bool_decide (n > 0)) eqn:Hpositive.
    - iApply @wp_value. by iApply ("HΦ" with "[] Hres").
    - apply bool_decide_eq_false in Hpositive.
      change (n <= 0) in Hpositive. rewrite bool_decide_false; last by intros H; apply H.
      wp_bind. iApply (wp_deref with "Hres"); [by right|apply val_to_of_loc|exact Hres|done|].
      iNext. iIntros (st') "Hres". rewrite (mem_cast_id_int _ _ _ Hv).
      iApply (wp_integer_cast _ _ n); first done.
      { have H : n = -1 \/ n = 0 by lia. destruct H as [-> | ->]; done. }
      iIntros (r Hr). by iApply ("HΦ" with "[] Hres").
  Qed.
End Normalize.

Inductive table_kind := BooleanTable | MappingTable | SequenceTable.
Definition suite_member k : var_name :=
  match k with
  | BooleanTable => "tp_as_number"
  | MappingTable => "tp_as_mapping"
  | SequenceTable => "tp_as_sequence"
  end.
Definition suite_layout k :=
  match k with
  | BooleanTable => struct_number
  | MappingTable => struct_mapping
  | SequenceTable => struct_sequence
  end.
Definition slot_member k : var_name :=
  match k with
  | BooleanTable => "nb_bool"
  | MappingTable => "mp_length"
  | SequenceTable => "sq_length"
  end.

Record truth_symbols := {
  true_object : loc;
  false_object : loc;
  none_object : loc;
  type_api : loc;
}.

Definition truth_body env :=
  impl_PyObject_IsTrue (false_object env) (none_object env) (true_object env) (type_api env).

Inductive route := Immediate (b : bool) | Test (f : addr) | LengthTest (f : addr).

Definition table_route (targets : table_kind -> option addr) :=
  match targets BooleanTable, targets MappingTable, targets SequenceTable with
  | Some fn, _, _ => Test fn
  | None, Some fn, _ | None, None, Some fn => LengthTest fn
  | None, None, None => Immediate true
  end.

Definition truth_route_at env (p : loc) targets :=
  if bool_decide (p.2 = (true_object env).2) then Immediate true
  else if bool_decide (p.2 = (false_object env).2) then Immediate false
  else if bool_decide (p.2 = (none_object env).2) then Immediate false
  else table_route targets.

Local Ltac enter :=
  iApply wps_goto;
    [rewrite /truth_blocks lookup_fmap /truth_body /impl_PyObject_IsTrue;
     cbn [f_code]; repeat (rewrite lookup_insert_ne; last by discriminate);
     rewrite lookup_insert; done
    |iNext].

Section Dispatch.
  Context `{!refinedcG Σ} {E : Type}.
  Local Notation result := (api_result bool E).
  Implicit Types (Φ : result -> iProp Σ).

  Definition truth_view k p t table target : iProp Σ :=
    (object_type p t ∗ ptr_field t struct__typeobject (suite_member k) table ∗
      nullable_method table (suite_layout k) (slot_member k) target)%I.

  (* Close each field borrow before transferring R to a callback. *)
  Definition truth_tables p (targets : table_kind -> option addr) (R : iProp Σ) : iProp Σ :=
    (□ ∀ k, R -∗ ∃ t m, truth_view k p t m (targets k) ∗ (truth_view k p t m (targets k) -∗ R))%I.

  Definition truth_result Φ v : iProp Σ :=
    (∃ out, ⌜val_to_Z v i32 = Some (truth_number out)⌝ ∗ Φ out)%I.

  Definition length_result Φ v : iProp Σ :=
    (∃ out, ⌜val_to_Z v ssize_t = Some (length_number out)⌝ ∗ Φ (length_truth out))%I.

  Definition callback_post k Φ :=
    match k with BooleanTable => truth_result Φ | _ => length_result Φ end.

  Definition follow r p Φ : iProp Σ :=
    match r with
    | Immediate b => Φ (Returned b)
    | Test fn => WP call_ptr (fn_loc fn) p {{ truth_result Φ }}
    | LengthTest fn => WP call_ptr (fn_loc fn) p {{ length_result Φ }}
    end.

  Definition finish env a res Φ s :=
    (WPs s {{ truth_blocks (truth_body env) a res,
             truth_stack ssize_t a res (truth_result Φ) }})%I.

  Local Lemma wps_result env a res p v n out Φ :
    has_layout_loc a void* -> val_to_Z v ssize_t = Some n ->
    -1 <= n -> normalized n = truth_number out ->
    a ↦ val_of_loc p -∗ res ↦|it_layout ssize_t| -∗ Φ out -∗
    finish env a res Φ (Val res <-{IntOp ssize_t} Val v; Goto "#3")%E.
  Proof.
    iIntros (Ha Hv Hn Hout) "Ha Hres HΦ". rewrite /finish.
    have Hlayout := val_to_Z_length _ _ _ Hv.
    iApply (wps_store _ _ _ (IntOp ssize_t) with "Hres"); first done.
    iIntros (Hres) "Hres". enter. rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply (wp_normalize _ _ _ _ Hres Hv Hn with "Hres").
    iIntros (r Hr) "Hres". iApply wps_return.
    iSplitL "Ha". { iExists (val_of_loc p). iFrame. eauto using val_of_loc_n_length. }
    iSplitL "Hres". { iExists v. by iFrame. }
    iExists out. iFrame. by rewrite Hout in Hr.
  Qed.

  Definition handler_expr k f (a : loc) :=
    (Call (use{PtrOp} ((type_member (suite_member k) f a)
      at{suite_layout k} (slot_member k))) [@{expr} use{PtrOp} (Val a) ])%E.

  Local Lemma wp_handler k f a p t table fn Φ :
    has_layout_loc a void* ->
    fntbl_entry f impl_Py_TYPE -∗ a ↦ val_of_loc p -∗
    truth_view k p t table (Some fn) -∗
    (truth_view k p t table (Some fn) -∗ WP call_ptr (fn_loc fn) p {{ callback_post k Φ }}) -∗
    WP handler_expr k f a {{ v, a ↦ val_of_loc p ∗ callback_post k Φ v }}.
  Proof.
    iIntros (Ha) "#Htype Ha (Hobj & Htable & Hmethod) Hcall".
    iDestruct "Hmethod" as "[%Hnull|Hfield]"; first naive_solver.
    iPoseProof (read_type_member (suite_member k) f a p t table
      ltac:(destruct k; by eexists) Ha with "Htype") as "#Htable_read".
    iPoseProof (read_field _ _ _ (suite_layout k) (slot_member k) (fn_loc fn)
      with "Htable_read") as "#Hmethod_read". { destruct k; by eexists. }
    iApply wp_call_bind.
    iApply ("Hmethod_read" with "[$Ha $Hobj $Htable $Hfield]").
    iIntros "(((Ha & Hobj) & Htable) & Hfield)". simpl.
    iPoseProof (read_local a p Ha) as "#Harg".
    iApply ("Harg" with "Ha"). iIntros "Ha".
    iPoseProof ("Hcall" with "[$Hobj $Htable Hfield]") as "Hrun"; first by iRight.
    iApply (wp_wand with "Hrun"). iIntros (v) "Hv". iFrame.
  Qed.

  Definition promote k e :=
    match k with
    | BooleanTable => UnOp (CastOp (IntOp ssize_t)) (IntOp i32) e
    | _ => e
    end.

  Local Lemma wps_callback k env a res p t table fn Φ :
    has_layout_loc a void* ->
    fntbl_entry (type_api env) impl_Py_TYPE -∗ a ↦ val_of_loc p -∗
    res ↦|it_layout ssize_t| -∗ truth_view k p t table (Some fn) -∗
    (truth_view k p t table (Some fn) -∗ WP call_ptr (fn_loc fn) p {{ callback_post k Φ }}) -∗
    finish env a res Φ
      (Val res <-{IntOp ssize_t} promote k (handler_expr k (type_api env) a); Goto "#3")%E.
  Proof.
    iIntros (Ha) "Htype Ha Hres Hview Hcall".
    iPoseProof (wp_handler _ _ _ _ _ _ _ _ Ha with "Htype Ha Hview Hcall") as "Hrun".
    rewrite /finish. wps_bind. destruct k; rewrite /promote.
    { wp_bind. iApply (wp_wand with "Hrun"). iIntros (v) "[Ha Hv]".
      iDestruct "Hv" as (out Hv) "HΦ".
      destruct (normalized_bool out) as (Hrange & Hn & Hout).
      iApply (wp_integer_cast _ _ _ _ _ Hv Hrange). iIntros (v' Hv').
      iApply (wps_result _ _ _ _ _ _ _ _ Ha Hv' Hn Hout with "Ha Hres HΦ"). }
    all: iApply (wp_wand with "Hrun"); iIntros (v) "[Ha Hv]";
      iDestruct "Hv" as (out Hv) "HΦ";
      destruct (normalized_length out) as (Hn & Hout);
      iApply (wps_result _ _ _ _ _ _ _ _ Ha Hv Hn Hout with "Ha Hres HΦ").
  Qed.

  Definition probe_label k :=
    match k with BooleanTable => "#5" | MappingTable => "#7" | SequenceTable => "#9" end.
  Definition call_label k :=
    match k with BooleanTable => "#6" | MappingTable => "#8" | SequenceTable => "#10" end.
  Definition skip_label k :=
    match k with BooleanTable => "#7" | MappingTable => "#9" | SequenceTable => "#11" end.

  Local Lemma probe_block k env a res :
    truth_blocks (truth_body env) a res !! probe_label k =
    Some (if{IntOp i32, None}:
      has_method (suite_layout k) (slot_member k) (type_member (suite_member k) (type_api env) a)
      then Goto (call_label k) else Goto (skip_label k))%E.
  Proof.
    destruct k; rewrite /truth_blocks lookup_fmap /truth_body /impl_PyObject_IsTrue;
      cbn [f_code probe_label]; repeat (rewrite lookup_insert_ne; last by discriminate);
      rewrite lookup_insert; done.
  Qed.

  Local Lemma callback_block k env a res :
    truth_blocks (truth_body env) a res !! call_label k =
    Some (Val res <-{IntOp ssize_t} promote k (handler_expr k (type_api env) a);
      Goto "#3")%E.
  Proof.
    destruct k; rewrite /truth_blocks lookup_fmap /truth_body /impl_PyObject_IsTrue;
      cbn [f_code call_label]; repeat (rewrite lookup_insert_ne; last by discriminate);
      rewrite lookup_insert; done.
  Qed.

  Local Lemma wps_probe k env a res p targets R Φ :
    has_layout_loc a void* ->
    fntbl_entry (type_api env) impl_Py_TYPE -∗ a ↦ val_of_loc p -∗ res ↦|it_layout ssize_t| -∗
    truth_tables p targets R -∗ R -∗
    (R -∗ match targets k with
      | Some fn => WP call_ptr (fn_loc fn) p {{ callback_post k Φ }}
      | None => a ↦ val_of_loc p -∗ res ↦|it_layout ssize_t| -∗
          finish env a res Φ (Goto (skip_label k))
      end) -∗
    finish env a res Φ (Goto (probe_label k)).
  Proof.
    iIntros (Ha) "#Htype Ha Hres #Htables HR Hnext".
    iDestruct ("Htables" $! k with "HR") as (t table) "[(Hobj & Htable & Hmethod) Hclose]".
    iPoseProof (read_type_member (suite_member k) _ a p t table
      ltac:(destruct k; by eexists) Ha with "Htype") as "#Hread".
    rewrite /finish. iApply wps_goto; first apply probe_block. iNext.
    wps_bind. iApply (wp_has_method with "Hread [$Ha $Hobj $Htable] Hmethod").
    { destruct k; by eexists. }
    iIntros "((Ha & Hobj) & Htable) Hmethod".
    destruct (targets k) as [fn|].
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iApply wps_goto; first apply callback_block. iNext.
      iApply (wps_callback k env _ _ _ _ _ _ _ Ha with "Htype Ha Hres [$Hobj $Htable $Hmethod]").
      iIntros "Hview". by iApply ("Hnext" with "(Hclose Hview)").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      iPoseProof ("Hclose" with "[$Hobj $Htable $Hmethod]") as "HR".
      iApply ("Hnext" with "HR Ha Hres").
  Qed.

  Local Lemma wps_default env a res p Φ :
    has_layout_loc a void* ->
    a ↦ val_of_loc p -∗ res ↦|it_layout ssize_t| -∗ Φ (Returned true) -∗
    finish env a res Φ (Goto "#11").
  Proof.
    iIntros (Ha) "Ha Hres HΦ". rewrite /finish. enter.
    iApply wps_return. iFrame "Hres".
    iSplitL "Ha". { iExists (val_of_loc p). iFrame. eauto using val_of_loc_n_length. }
    iExists (Returned true). by iFrame.
  Qed.

  (* Truth tests prefer mp_length over sq_length. The opposite order
     is used by PyObject_Size. *)
  Local Lemma wps_tables env a res p targets R Φ :
    has_layout_loc a void* ->
    fntbl_entry (type_api env) impl_Py_TYPE -∗ a ↦ val_of_loc p -∗ res ↦|it_layout ssize_t| -∗
    truth_tables p targets R -∗ R -∗ (R -∗ follow (table_route targets) p Φ) -∗
    finish env a res Φ (Goto "#5").
  Proof.
    iIntros (Ha) "#Htype Ha Hres #Htables HR Hnext". rewrite /table_route.
    iApply (wps_probe BooleanTable _ _ _ _ _ _ _ Ha with "Htype Ha Hres Htables HR").
    iIntros "HR". destruct (targets BooleanTable); first by iApply "Hnext".
    iIntros "Ha Hres".
    iApply (wps_probe MappingTable _ _ _ _ _ _ _ Ha with "Htype Ha Hres Htables HR").
    iIntros "HR". destruct (targets MappingTable); first by iApply "Hnext".
    iIntros "Ha Hres".
    iApply (wps_probe SequenceTable _ _ _ _ _ _ _ Ha with "Htype Ha Hres Htables HR").
    iIntros "HR". destruct (targets SequenceTable); first by iApply "Hnext".
    iIntros "Ha Hres". by iApply (wps_default with "Ha Hres (Hnext HR)").
  Qed.

  Definition valid_pointer (R : iProp Σ) p : iProp Σ :=
    (□ (R -∗ loc_in_bounds p 0 ∗ alloc_alive_loc p))%I.

  Definition valid_constants env p R : iProp Σ :=
    (valid_pointer R p ∗ valid_pointer R (true_object env) ∗
     valid_pointer R (false_object env) ∗ valid_pointer R (none_object env))%I.

  Definition global_expr (cast : bool) (q : loc) : expr :=
    if cast then UnOp (CastOp PtrOp) PtrOp (Val q) else Val q.

  Local Lemma wp_global cast q (Ψ : val -> iProp Σ) :
    Ψ (val_of_loc q) -∗ WP global_expr cast q {{ Ψ }}.
  Proof.
    iIntros "H". destruct cast.
    - iApply wp_cast_loc; first apply val_to_of_loc. by iNext.
    - by iApply @wp_value.
  Qed.

  Local Lemma wps_compare env a res p q cast R Φ join yes no :
    has_layout_loc a void* ->
    valid_pointer R p -∗ valid_pointer R q -∗ R -∗ a ↦ val_of_loc p -∗
    (R -∗ a ↦ val_of_loc p -∗
      finish env a res Φ (if bool_decide (p.2 = q.2) then yes else no)) -∗
    finish env a res Φ
      (if{IntOp i32, join}:
        BinOp (EqOp i32) PtrOp PtrOp (use{PtrOp} (Val a)) (global_expr cast q)
       then yes else no)%E.
  Proof.
    iIntros (Ha) "#Hp #Hq HR Ha Hnext".
    iAssert (loc_in_bounds p 0) as "#Hbp". { iDestruct ("Hp" with "HR") as "[$ _]". }
    iAssert (loc_in_bounds q 0) as "#Hbq". { iDestruct ("Hq" with "HR") as "[$ _]". }
    rewrite /finish. wps_bind. iApply wp_left_operand.
    iPoseProof (read_local a p Ha) as "#Harg".
    iApply ("Harg" with "Ha"). iIntros "Ha".
    set pv := val_of_loc p. wp_bind. subst pv. iApply wp_global.
    iApply (wp_ptr_relop with "Hbp Hbq");
      [apply val_to_of_loc|apply val_to_of_loc|apply val_of_Z_bool|done|].
    iSplit. { iDestruct ("Hp" with "HR") as "[_ $]". }
    iSplit. { iDestruct ("Hq" with "HR") as "[_ $]". }
    iNext. iApply wps_if; first apply i2v_bool_Some.
    destruct (bool_decide (p.2 = q.2)); iApply ("Hnext" with "HR Ha").
  Qed.

  Local Lemma wps_immediate env a res p Φ b :
    has_layout_loc a void* ->
    a ↦ val_of_loc p -∗ res ↦|it_layout ssize_t| -∗ Φ (Returned b) -∗
    finish env a res Φ (Return (i2v (truth_int IsTrue b) i32)).
  Proof.
    iIntros (Ha) "Ha Hres HΦ". rewrite /finish. iApply wps_return. iFrame "Hres".
    iSplitL "Ha". { iExists (val_of_loc p). iFrame. eauto using val_of_loc_n_length. }
    iExists (Returned b). iFrame. by destruct b.
  Qed.

  (* The three singleton comparisons bypass all slot dispatch. *)
  Lemma wp_truth_dispatch env api p targets R Φ :
    fntbl_entry api (truth_body env) -∗ fntbl_entry (type_api env) impl_Py_TYPE -∗
    valid_constants env p R -∗ truth_tables p targets R -∗ R -∗
    (R -∗ follow (truth_route_at env p targets) p Φ) -∗
    run (truth_binding IsTrue api) p Φ.
  Proof.
    iIntros "Hfn #Htype (#Hp & #Ht & #Hf & #Hn) #Htables HR Hnext".
    iApply (wp_truth_stack _ _ ssize_t _ (truth_result Φ) with "Hfn"); [done|done|done|].
    iIntros (a res Ha) "Ha Hres". rewrite /truth_route_at.
    enter.
    iApply (wps_compare env a res p (true_object env) true _ _ _ _ _ Ha with "Hp Ht HR Ha").
    iIntros "HR Ha". case_bool_decide.
    { rewrite /finish. enter. iApply (wps_immediate with "Ha Hres (Hnext HR)"); done. }
    rewrite /finish. enter. enter.
    iApply (wps_compare env a res p (false_object env) true _ _ _ _ _ Ha with "Hp Hf HR Ha").
    iIntros "HR Ha". case_bool_decide.
    { rewrite /finish. enter. iApply (wps_immediate with "Ha Hres (Hnext HR)"); done. }
    rewrite /finish. enter. enter.
    iApply (wps_compare env a res p (none_object env) false _ _ _ _ _ Ha with "Hp Hn HR Ha").
    iIntros "HR Ha". case_bool_decide.
    { rewrite /finish. enter. iApply (wps_immediate with "Ha Hres (Hnext HR)"); done. }
    by iApply (wps_tables with "Htype Ha Hres Htables HR Hnext").
  Qed.
End Dispatch.
