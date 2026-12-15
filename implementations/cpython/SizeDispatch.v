From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Length.
From SnakeEyes.CAPI Require Import Unary Binary.
From SnakeEyes.CPython Require Import Fields SizeCode.

Local Open Scope string_scope.

(* Check the generated layouts against the offsets checked by the
   generator's C assertions. *)
Lemma size_layouts :
  ly_size struct__object = 16%nat /\
  ly_size struct__typeobject = 416%nat /\
  ly_size struct_sequence = 80%nat /\
  ly_size struct_mapping = 24%nat /\
  offset_of (sl_members struct__object) "ob_type" = Some 8%nat /\
  offset_of (sl_members struct__typeobject) "tp_as_sequence" = Some 104%nat /\
  offset_of (sl_members struct__typeobject) "tp_as_mapping" = Some 112%nat /\
  offset_of (sl_members struct_sequence) "sq_length" = Some 0%nat /\
  offset_of (sl_members struct_mapping) "mp_length" = Some 0%nat.
Proof. done. Qed.

Inductive suite := SeqMethods | MapMethods.

Definition table_name k : var_name :=
  match k with SeqMethods => "tp_as_sequence" | MapMethods => "tp_as_mapping" end.
Definition table_layout k :=
  match k with SeqMethods => struct_sequence | MapMethods => struct_mapping end.
Definition length_name k : var_name :=
  match k with SeqMethods => "sq_length" | MapMethods => "mp_length" end.

Definition first_suite protocol :=
  match protocol with ObjectSize | SequenceSize => SeqMethods | MappingSize => MapMethods end.
Definition other_suite k :=
  match k with SeqMethods => MapMethods | MapMethods => SeqMethods end.

Section Dispatch.
  Context `{!refinedcG Σ}.

  Definition object_type p t := ptr_field p struct__object "ob_type" t.
  Definition methods k t m := ptr_field t struct__typeobject (table_name k) m.
  Definition method k m target := nullable_method m (table_layout k) (length_name k) target.

  Definition method_view k p t m target : iProp Σ :=
    (object_type p t ∗ methods k t m ∗ method k m target)%I.

  (* Borrow the relevant fields just long enough to select a callback.
     Closing this view restores R before control leaves the dispatcher. *)
  Definition method_access k p target (R : iProp Σ) : iProp Σ :=
    (∃ t m, method_view k p t m target ∗ (method_view k p t m target -∗ R))%I.

  Lemma wp_Py_TYPE f p t :
    fntbl_entry f impl_Py_TYPE -∗ reads_ptr (object_type p t) (call_ptr f p) t.
  Proof.
    iIntros "#Hfn !>" (Φ) "Htype HΦ". iApply (wp_unary with "Hfn").
    iIntros (a Q Ha) "Ha". rewrite /subst_stmt /subst_l /subst /=.
    iPoseProof (read_local a p Ha) as "#Hlocal".
    iPoseProof (read_field _ _ _ struct__object "ob_type" t with "Hlocal") as "#Hread".
    { by eexists. }
    wps_bind. iApply ("Hread" with "[$Ha $Htype]"). iIntros "[Ha Htype]".
    iApply wps_return. iSplitL "Ha".
    - iExists (val_of_loc p). iFrame. eauto using val_of_loc_n_length.
    - by iApply "HΦ".
  Qed.

  Definition table_expr k (f a : loc) : expr :=
    (use{PtrOp} ((LValue (Call (Val f)
      [@{expr} UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val a)) ]))
      at{struct__typeobject} (table_name k)))%E.

  Lemma read_table k f a p t m :
    has_layout_loc a void* ->
    fntbl_entry f impl_Py_TYPE -∗
    reads_ptr ((a ↦ val_of_loc p ∗ object_type p t) ∗ methods k t m) (table_expr k f a) m.
  Proof.
    intros Ha. iIntros "#Hfn". iApply read_field. { destruct k; by eexists. }
    iIntros "!>" (Φ) "[Ha Htype] HΦ". iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local a p Ha) as "#Hlocal".
    iPoseProof (read_cast with "Hlocal") as "#Hcast".
    iApply ("Hcast" with "Ha"). iIntros "Ha".
    iPoseProof (wp_Py_TYPE _ p t with "Hfn") as "#Hcall".
    iApply ("Hcall" with "Htype"). iIntros "Htype". iApply "HΦ". iFrame.
  Qed.

  Definition has_length k (e : expr) : expr :=
    (e &&{PtrOp, PtrOp, i32} (use{PtrOp} (e at{table_layout k} (length_name k))))%E.

  Local Lemma wps_check Q Φ k join yes no P e m target :
    reads_ptr P e m -∗ P -∗ method k m target -∗
    (P -∗ method k m target -∗ WPs (if target is Some _ then yes else no) {{ Q, Φ }}) -∗
    WPs (if{IntOp i32, join}: has_length k e then yes else no) {{ Q, Φ }}.
  Proof.
    iIntros "#Hread HP Hmethod Hnext". wps_bind.
    iApply (wp_method_check _ _ _ (table_layout k) (length_name k) target
      with "Hread HP Hmethod"). { destruct k; by eexists. }
    iIntros "HP Hmethod". destruct target.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      by iApply ("Hnext" with "HP Hmethod").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      by iApply ("Hnext" with "HP Hmethod").
  Qed.

  Local Lemma wps_probe Q Φ k f a p m t table target yes no :
    has_layout_loc a void* ->
    fntbl_entry f impl_Py_TYPE -∗ a ↦ val_of_loc p -∗ m ↦|void*| -∗
    method_view k p t table target -∗
    (⌜has_layout_loc m void*⌝ -∗ a ↦ val_of_loc p -∗ m ↦ val_of_loc table -∗
     method_view k p t table target -∗ WPs (if target is Some _ then yes else no) {{ Q, Φ }}) -∗
    WPs (Val m <-{PtrOp} table_expr k f a;
      if{IntOp i32, Some "#2"}: has_length k (use{PtrOp} (Val m)) then yes else no) {{ Q, Φ }}.
  Proof.
    iIntros (Ha) "#Hfn Ha Hm (Htype & Htable & Hmethod) Hnext".
    iPoseProof (read_table k f a p t table Ha with "Hfn") as "#Hread".
    wps_bind. iApply ("Hread" with "[$Ha $Htype $Htable]").
    iIntros "((Ha & Htype) & Htable)".
    iApply (wps_store _ _ _ PtrOp with "Hm"); first apply val_of_loc_n_length.
    iIntros (Hm) "Hm". iPoseProof (read_local m table Hm) as "#Hlocal".
    iApply (wps_check _ _ k with "Hlocal Hm Hmethod").
    iIntros "Hm Hmethod". iApply ("Hnext" with "[] Ha Hm"); first done. by iFrame.
  Qed.

  Definition stack_post (a m len : loc) (Φ : val -> iProp Σ) v : iProp Σ :=
    (a ↦|void*| ∗ m ↦|void*| ∗ len ↦|it_layout ssize_t| ∗ Φ v)%I.

  Definition length_return (Φ : val -> iProp Σ) v : iProp Σ :=
    (⌜∃ n, val_to_Z v ssize_t = Some n⌝ ∗ Φ v)%I.

  Local Lemma wps_invoke Q Φ k a p m len t table fn :
    has_layout_loc a void* -> has_layout_loc m void* ->
    a ↦ val_of_loc p -∗ m ↦ val_of_loc table -∗ len ↦|it_layout ssize_t| -∗
    method_view k p t table (Some fn) -∗
    (method_view k p t table (Some fn) -∗ WP call_ptr (fn_loc fn) p {{ length_return Φ }}) -∗
    WPs (Val len <-{IntOp ssize_t}
        Call (use{PtrOp} ((!{PtrOp} (Val m)) at{table_layout k} (length_name k)))
             [@{expr} use{PtrOp} (Val a) ];
        Return (use{IntOp ssize_t} (Val len))) {{ Q, stack_post a m len Φ }}.
  Proof.
    iIntros (Ha Hm) "Ha Hm Hlen (Htype & Htable & Hmethod) Hcall".
    iDestruct "Hmethod" as "[%Hnull|Hfield]"; first naive_solver.
    iPoseProof (read_local m table Hm) as "#Hmread".
    iPoseProof (read_field _ _ _ (table_layout k) (length_name k) (fn_loc fn)
      with "Hmread") as "#Hmethod". { destruct k; by eexists. }
    wps_bind. iApply wp_call_bind.
    iApply ("Hmethod" with "[$Hm $Hfield]"). iIntros "[Hm Hfield]". simpl.
    iPoseProof (read_local a p Ha) as "#Haread".
    iApply ("Haread" with "Ha"). iIntros "Ha".
    iPoseProof ("Hcall" with "[$Htype $Htable Hfield]") as "Hrun"; first by iRight.
    iApply (wp_wand with "Hrun"). iIntros (v) "[%Hv HΦ]".
    destruct Hv as (n & Hn). have Hlayout := val_to_Z_length _ _ _ Hn.
    iApply (wps_store _ _ _ (IntOp ssize_t) with "Hlen"); first done.
    iIntros (Hlen) "Hlen". wps_bind.
    iApply (wp_deref with "Hlen"); [by right|apply val_to_of_loc|exact Hlen|done|].
    iNext. iIntros (st) "Hlen". rewrite (mem_cast_id_int _ _ _ Hn).
    iApply wps_return. iFrame "HΦ".
    iSplitL "Ha". { iExists (val_of_loc p). iFrame. eauto using val_of_loc_n_length. }
    iSplitL "Hm". { iExists (val_of_loc table). iFrame. eauto using val_of_loc_n_length. }
    iExists v. by iFrame.
  Qed.

  (* The symbols used by the generated bodies. The mapping routine can
     serve as a direct entry point or the fallback of PyObject_Size. *)
  Record imports := {
    py_type : loc;
    null_error : loc;
    type_error : loc;
    mapping_size : loc;
    no_length_msg : loc;
    not_sequence_msg : loc;
    not_mapping_msg : loc;
  }.

  Definition size_body protocol env :=
    match protocol with
    | ObjectSize => impl_PyObject_Size (mapping_size env) (py_type env) (null_error env)
    | SequenceSize => impl_PySequence_Size (no_length_msg env) (not_sequence_msg env)
        (py_type env) (null_error env) (type_error env)
    | MappingSize => impl_PyMapping_Size (no_length_msg env) (not_mapping_msg env)
        (py_type env) (null_error env) (type_error env)
    end.

  Definition arg_name protocol : var_name :=
    match protocol with ObjectSize | MappingSize => "o" | SequenceSize => "s" end.

  Definition size_blocks protocol env (a m len : loc) :=
    subst_stmt [(arg_name protocol, val_of_loc a); ("m", val_of_loc m);
      ("len", val_of_loc len)] <$> f_code (size_body protocol env).

  Local Lemma wp_size_stack protocol env api p Φ :
    fntbl_entry api (size_body protocol env) -∗
    (∀ a m len, ⌜has_layout_loc a void*⌝ -∗ a ↦ val_of_loc p -∗
      m ↦|void*| -∗ len ↦|it_layout ssize_t| -∗
      WPs Goto "#0" {{ size_blocks protocol env a m len, stack_post a m len Φ }}) -∗
    WP call_ptr api p {{ Φ }}.
  Proof.
    iIntros "Hfn Hbody".
    have Hargs : f_args (size_body protocol env) = [(arg_name protocol, void*)] by destruct protocol; done.
    have Hlocals : f_local_vars (size_body protocol env) = [("m", void*); ("len", it_layout ssize_t)]
      by destruct protocol; done.
    have Hinit : f_init (size_body protocol env) = "#0" by destruct protocol; done.
    iApply (wp_call (val_of_loc api) [val_of_loc p] with "Hfn").
    - apply val_to_of_loc.
    - rewrite Hargs. constructor; [apply val_of_loc_n_length|constructor].
    - rewrite Hargs Hlocals Hinit. iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst. inversion Htail; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|m [|len [|? ?]]]; try discriminate. simpl.
      iDestruct "Hargs" as "[Ha _]". iDestruct "Hlocals" as "(Hm & Hlen & _)".
      iExists (stack_post a m len Φ). iSplitL.
      + by iApply ("Hbody" with "[] Ha Hm Hlen").
      + iIntros (v) "(Ha & Hm & Hlen & HΦ)". by iFrame.
  Qed.

  Definition fallback protocol env p Φ : iProp Σ :=
    (∀ a m len, ⌜has_layout_loc a void*⌝ -∗ a ↦ val_of_loc p -∗
      m ↦|void*| -∗ len ↦|it_layout ssize_t| -∗
      WPs Goto "#2" {{ size_blocks protocol env a m len, stack_post a m len Φ }})%I.

  Local Lemma view_bounds k p t table target :
    method_view k p t table target -∗ loc_in_bounds p 0.
  Proof.
    iIntros "[Htype _]". by iApply (field_bounds with "Htype").
  Qed.

  Local Ltac jump :=
    iApply wps_goto; [rewrite /size_blocks lookup_fmap /=; done|iNext].

  (* All three routines first check for NULL, read their primary table
     and call its length slot when present. Block #2 is the code path for
     an absent slot, specialized below for each entry point. *)
  Lemma wp_size_dispatch protocol env api p target R Φ :
    fntbl_entry (py_type env) impl_Py_TYPE -∗ fntbl_entry api (size_body protocol env) -∗
    method_access (first_suite protocol) p target R -∗
    (R -∗ match target with
      | Some fn => WP call_ptr (fn_loc fn) p {{ length_return Φ }}
      | None => fallback protocol env p Φ
      end) -∗ WP call_ptr api p {{ Φ }}.
  Proof.
    iIntros "#Htype Hfn Haccess Hnext". iDestruct "Haccess" as (t table) "[Hview Hclose]".
    iDestruct (view_bounds with "Hview") as "#Hp".
    iApply (wp_size_stack with "Hfn"). iIntros (a m len Ha) "Ha Hm Hlen".
    destruct protocol.
    all: jump.
    all: rewrite /subst_stmt /subst_l /subst /=; wps_bind; wp_bind.
    all: iPoseProof (read_local a p Ha) as "#Harg";
      iApply ("Harg" with "Ha"); iIntros "Ha".
    all: iApply (wp_test_nonnull with "Hp"); iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    all: jump; rewrite /subst_stmt /subst_l /subst /=; jump.
    all: rewrite /subst_stmt /subst_l /subst /=.
    all: iApply (wps_probe _ _ _ _ _ _ _ _ _ _ _ _ Ha with "Htype Ha Hm Hview").
    all: iIntros (Hm) "Ha Hm Hview"; destruct target as [fn|].
    all: jump; rewrite /subst_stmt /subst_l /subst /=.
    1,3,5: iApply (wps_invoke _ _ _ _ _ _ _ _ _ _ Ha Hm with "Ha Hm Hlen Hview");
      iIntros "Hview"; by iApply ("Hnext" with "(Hclose Hview)").
    all: iPoseProof ("Hnext" with "(Hclose Hview)") as "Hmiss";
      iApply ("Hmiss" with "[] Ha [Hm] Hlen"); first done.
    all: iExists (val_of_loc table); iFrame; eauto using val_of_loc_n_length.
  Qed.

  Lemma object_fallback env p Φ :
    WP call_ptr (mapping_size env) p {{ Φ }} -∗ fallback ObjectSize env p Φ.
  Proof.
    iIntros "Hmapping" (a m len Ha) "Ha Hm Hlen".
    jump. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local a p Ha) as "#Harg".
    iApply ("Harg" with "Ha"). iIntros "Ha".
    iApply (wp_wand with "Hmapping"). iIntros (v) "HΦ".
    iApply wps_return. iFrame "Hm Hlen HΦ".
    iExists (val_of_loc p). iFrame. eauto using val_of_loc_n_length.
  Qed.

  Inductive diagnostic := NoLength | NotSequence | NotMapping.

  Definition message env d :=
    match d with
    | NoLength => no_length_msg env
    | NotSequence => not_sequence_msg env
    | NotMapping => not_mapping_msg env
    end.

  Definition issue {A} k (other : option A) :=
    match other with
    | None => NoLength
    | Some _ => match k with SeqMethods => NotSequence | MapMethods => NotMapping end
    end.

  Definition report env d p (Φ : val -> iProp Σ) : iProp Σ :=
    (WP call_pair (type_error env) (message env d) p {{ _, Φ (i2v (-1) ssize_t) }})%I.

  Local Lemma wps_report Q env d p a m len Φ :
    has_layout_loc a void* ->
    a ↦ val_of_loc p -∗ m ↦|void*| -∗ len ↦|it_layout ssize_t| -∗ report env d p Φ -∗
    WPs (expr: (Call (Val (type_error env)) [@{expr} Val (message env d);
              use{PtrOp} (Val a) ]);
        Return (UnOp (CastOp (IntOp ssize_t)) (IntOp i32)
                     (UnOp NegOp (IntOp i32) (i2v 1 i32)))) {{ Q, stack_post a m len Φ }}.
  Proof.
    iIntros (Ha) "Ha Hm Hlen Hreport". wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl. iApply @wp_value. simpl.
    iPoseProof (read_local a p Ha) as "#Harg".
    iApply ("Harg" with "Ha"). iIntros "Ha".
    iApply (wp_wand with "Hreport"). iIntros (v) "HΦ".
    iApply wps_exprs. iApply step_fupd_intro; first done. iModIntro.
    wps_bind. wp_bind.
    iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
    iApply (wp_cast_int _ _ (i2v (-1) ssize_t) (-1)); [done|done|]. iNext.
    iApply wps_return. iFrame "Hm Hlen HΦ".
    iExists (val_of_loc p). iFrame. eauto using val_of_loc_n_length.
  Qed.

  Definition protocol_of k :=
    match k with SeqMethods => SequenceSize | MapMethods => MappingSize end.

  (* A protocol-specific query consults the other method table to select
     a diagnostic. It never calls the other length slot. *)
  Lemma protocol_fallback env k p other R Φ :
    fntbl_entry (py_type env) impl_Py_TYPE -∗ method_access (other_suite k) p other R -∗
    (R -∗ report env (issue k other) p Φ) -∗ fallback (protocol_of k) env p Φ.
  Proof.
    iIntros "#Htype Haccess Hnext" (a m len Ha) "Ha Hm Hlen".
    iDestruct "Haccess" as (t table) "[(Hobj & Htable & Hmethod) Hclose]".
    iPoseProof (read_table (other_suite k) _ a p t table Ha with "Htype") as "#Hread".
    destruct k.
    all: jump; rewrite /subst_stmt /subst_l /subst /=.
    all: iApply (wps_check with "Hread [$Ha $Hobj $Htable] Hmethod");
      iIntros "((Ha & Hobj) & Htable) Hmethod".
    all: iPoseProof ("Hclose" with "[$Hobj $Htable $Hmethod]") as "HR";
      iPoseProof ("Hnext" with "HR") as "Hreport"; destruct other.
    all: jump; rewrite /subst_stmt /subst_l /subst /=.
    2,4: jump; rewrite /subst_stmt /subst_l /subst /=.
    all: iApply (wps_report with "Ha Hm Hlen Hreport"); done.
  Qed.
End Dispatch.
