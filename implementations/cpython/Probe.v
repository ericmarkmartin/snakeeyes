From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Protocol.
From SnakeEyes.CAPI Require Import Unary Branch Protocol.
From SnakeEyes.CPython Require Import Fields SizeDispatch TruthOps ProtocolCode.

Local Open Scope string_scope.

Definition present {A} (target : option A) := if target is Some _ then true else false.
Definition pointer (target : option addr) := default NULL_loc (fn_loc <$> target).

Section Flags.
  Context `{!refinedcG Σ}.

  (* An expression with an exact C boolean result. Every read restores
     its input so a second check can use the same table or local. *)
  Definition reads_flag (P : iProp Σ) (e : expr) (b : bool) : iProp Σ :=
    (□ ∀ Φ : val -> iProp Σ, P -∗
      (∀ v, ⌜val_to_Z v i32 = Some (bool_to_Z b)⌝ -∗ P -∗ Φ v) -∗ WP e {{ Φ }})%I.

  Lemma flag_access P Q e b :
    (□ (P -∗ Q ∗ (Q -∗ P))) -∗ reads_flag Q e b -∗ reads_flag P e b.
  Proof.
    iIntros "#Hget #Hread !>" (Φ) "HP HΦ".
    iDestruct ("Hget" with "HP") as "[HQ Hclose]".
    iApply ("Hread" with "HQ"). iIntros (v Hv) "HQ".
    by iApply ("HΦ" with "[] (Hclose HQ)").
  Qed.

  Lemma flag_branch P e b yes no (Φ : val -> iProp Σ) :
    reads_flag P e b -∗ P -∗ (P -∗ WP (if b then yes else no) {{ Φ }}) -∗
    WP IfE (IntOp i32) e yes no {{ Φ }}.
  Proof.
    iIntros "#Hread HP Hnext". wp_bind.
    iApply ("Hread" with "HP"). iIntros (v Hv) "HP".
    iApply (wp_if_int _ _ _ _ _ _ Hv). destruct b; by iApply "Hnext".
  Qed.

  Lemma flag_and P a b x y :
    reads_flag P a x -∗
    (□ (⌜x = true⌝ -∗ reads_flag P b y)) -∗
    reads_flag P (LogicalAnd (IntOp i32) (IntOp i32) i32 a b) (x && y).
  Proof.
    iIntros "#Ha #Hb !>" (Φ) "HP HΦ". rewrite /LogicalAnd.
    iApply (flag_branch with "Ha HP"). iIntros "HP". destruct x.
    - iPoseProof ("Hb" with "[]") as "#Hread"; first done.
      iApply (flag_branch with "Hread HP"). iIntros "HP".
      destruct y; iApply @wp_value; by iApply ("HΦ" with "[] HP").
    - iApply @wp_value. by iApply ("HΦ" with "[] HP").
  Qed.

  Lemma flag_or P a b x y :
    reads_flag P a x -∗ reads_flag P b y -∗
    reads_flag P (LogicalOr (IntOp i32) (IntOp i32) i32 a b) (x || y).
  Proof.
    iIntros "#Ha #Hb !>" (Φ) "HP HΦ". rewrite /LogicalOr.
    iApply (flag_branch with "Ha HP"). iIntros "HP". destruct x.
    - iApply @wp_value. by iApply ("HΦ" with "[] HP").
    - iApply (flag_branch with "Hb HP"). iIntros "HP".
      destruct y; iApply @wp_value; by iApply ("HΦ" with "[] HP").
  Qed.

  Lemma flag_function P e target :
    reads_ptr P e (pointer target) -∗ reads_flag P (nonnull e) (present target).
  Proof.
    iIntros "#Hread !>" (Φ) "HP HΦ". iApply wp_left_operand.
    iApply ("Hread" with "HP"). iIntros "HP". iApply (wp_not_null with "[]").
    { destruct target as [a|]; [by rewrite /wp_if_precond /pointer /fn_loc|iApply wp_if_precond_null]. }
    iApply ("HΦ" with "[] HP"). iPureIntro. rewrite i2v_bool_Some.
    destruct target as [a|]; rewrite /pointer /=.
    - rewrite bool_decide_true; [done|by discriminate].
    - rewrite bool_decide_false; [done|by intros H; apply H].
  Qed.

  Lemma flag_in_bounds P e p :
    loc_in_bounds p 0 -∗ reads_ptr P e p -∗ reads_flag P (nonnull e) true.
  Proof.
    iIntros "#Hp #Hread !>" (Φ) "HP HΦ". iApply wp_left_operand.
    iApply ("Hread" with "HP"). iIntros "HP".
    iApply (wp_not_null with "[]"); first by iApply wp_if_precond_alloc.
    iDestruct (loc_in_bounds_has_alloc_id with "Hp") as %[i Hi].
    rewrite (bool_decide_true (p <> NULL_loc)); last by intros ->.
    by iApply ("HΦ" with "[] HP").
  Qed.

  Lemma flag_method P e l sl name target :
    is_Some (index_of (sl_members sl) name) ->
    reads_ptr P e l -∗
    reads_flag (P ∗ nullable_method l sl name target) (has_method sl name e) (present target).
  Proof.
    intros Hname. iIntros "#Hread !>" (Φ) "[HP Hmethod] HΦ".
    iApply (wp_has_method with "Hread HP Hmethod"); first done.
    iIntros "HP Hmethod". iApply ("HΦ" with "[] [$HP $Hmethod]"). by destruct target.
  Qed.

  (* A guarded access in left-associated C syntax, (guard && table) &&
     table->field. The second operand is safe once the guard succeeds. *)
  Lemma flag_guarded_method P guard e l sl name target :
    is_Some (index_of (sl_members sl) name) ->
    reads_flag P guard true -∗ reads_ptr P e l -∗
    reads_flag (P ∗ nullable_method l sl name target)
      (LogicalAnd (IntOp i32) (IntOp i32) i32
        (LogicalAnd (IntOp i32) (IntOp i32) i32 guard (nonnull e))
        (nonnull (use{PtrOp} (e at{sl} name))%E)) (present target).
  Proof.
    intros Hname. iIntros "#Hguard #Hread !>" (Φ) "[HP Hmethod] HΦ".
    iDestruct "Hmethod" as "[%Hnull|Hfield]".
    - destruct Hnull as (-> & ->).
      iPoseProof (flag_function _ _ None with "Hread") as "#Hnull".
      iPoseProof (flag_and _ _ _ _ false with "Hguard []") as "#Hfirst".
      { iIntros "!> _". iApply "Hnull". }
      iPoseProof (flag_and _ _ (nonnull (use{PtrOp} (e at{sl} name))%E) _ false
        with "Hfirst []") as "#Htest". { iIntros "!> %H". discriminate. }
      iApply ("Htest" with "HP"). iIntros (v Hv) "HP".
      iApply ("HΦ" with "[] [$HP]"); first done. by iLeft.
    - iDestruct (field_bounds with "Hfield") as "#Hbounds".
      iPoseProof (flag_in_bounds with "Hbounds Hread") as "#Htable".
      iPoseProof (flag_and _ _ _ _ true with "Hguard []") as "#Hfirst".
      { iIntros "!> _". iApply "Htable". }
      iPoseProof (read_field _ _ _ sl name (pointer target) Hname with "Hread") as "#Hmember".
      iPoseProof (flag_function _ _ target with "Hmember") as "#Hslot".
      iPoseProof (flag_access (P ∗ ptr_field l sl name (pointer target))%I
        with "[] Hfirst") as "#Hboth".
      { iIntros "!> [$ H]". iIntros "HP". iFrame. }
      iPoseProof (flag_and _ _ _ _ (present target) with "Hboth []") as "#Htest".
      { iIntros "!> _". iApply "Hslot". }
      iApply ("Htest" with "[$HP $Hfield]"). iIntros (v Hv) "[HP Hfield]".
      iApply ("HΦ" with "[] [$HP Hfield]"); first done. by iRight.
  Qed.
End Flags.

Lemma protocol_layouts :
  sl_members struct__object = sl_members SizeCode.struct__object /\
  sl_members struct__typeobject = sl_members TruthCode.struct__typeobject /\
  ly_size struct_asynchronous = 32%nat /\
  ly_size struct_buffer = 16%nat /\
  offset_of (sl_members struct__typeobject) "tp_as_async" = Some 80%nat /\
  offset_of (sl_members struct__typeobject) "tp_as_buffer" = Some 160%nat /\
  offset_of (sl_members struct__typeobject) "tp_flags" = Some 168%nat /\
  offset_of (sl_members struct__typeobject) "tp_iternext" = Some 224%nat /\
  offset_of (sl_members struct_number) "nb_int" = Some 128%nat /\
  offset_of (sl_members struct_number) "nb_float" = Some 144%nat /\
  offset_of (sl_members struct_number) "nb_index" = Some 264%nat /\
  offset_of (sl_members struct_sequence) "sq_item" = Some 24%nat /\
  offset_of (sl_members struct_mapping) "mp_subscript" = Some 8%nat /\
  offset_of (sl_members struct_asynchronous) "am_anext" = Some 16%nat /\
  offset_of (sl_members struct_buffer) "bf_getbuffer" = Some 0%nat.
Proof. done. Qed.

Section Stack.
  Context `{!refinedcG Σ}.

  Definition local_blocks fn arg tmp (a m : loc) :=
    subst_stmt [(arg, val_of_loc a); (tmp, val_of_loc m)] <$> f_code fn.

  Definition local_post a m (Φ : val -> iProp Σ) v : iProp Σ :=
    (a ↦|void*| ∗ m ↦|void*| ∗ Φ v)%I.

  Lemma wp_one_local arg tmp fn api p Φ :
    f_args fn = [(arg, void*)] -> f_local_vars fn = [(tmp, void*)] ->
    f_init fn = "#0" ->
    fntbl_entry api fn -∗
    (∀ a m, ⌜has_layout_loc a void*⌝ -∗ a ↦ val_of_loc p -∗ m ↦|void*| -∗
       WPs Goto "#0" {{ local_blocks fn arg tmp a m, local_post a m Φ }}) -∗
    WP call_ptr api p {{ Φ }}.
  Proof.
    iIntros (Hargs Hlocals Hinit) "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [val_of_loc p] with "Hfn").
    - apply val_to_of_loc.
    - rewrite Hargs. constructor; [apply val_of_loc_n_length|constructor].
    - rewrite Hargs Hlocals Hinit. iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst. inversion Htail; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|m [|? ?]]; try discriminate. simpl.
      iDestruct "Hargs" as "[Ha _]". iDestruct "Hlocals" as "[Hm _]".
      iExists (local_post a m Φ). iSplitL.
      + by iApply ("Hbody" with "[] Ha Hm").
      + iIntros (v) "(Ha & Hm & HΦ)". by iFrame.
  Qed.

  Lemma forget_pointer a p :
    has_layout_loc a void* -> a ↦ val_of_loc p -∗ a ↦|void*|.
  Proof.
    iIntros (Ha) "Ha". iExists (val_of_loc p). iFrame. eauto using val_of_loc_n_length.
  Qed.
End Stack.

Section TypeAccess.
  Context `{!refinedcG Σ}.

  Definition receiver_type (f a : loc) : expr :=
    Call (Val f) [@{expr} UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val a))%E ].

  Lemma read_receiver_type f a p t :
    has_layout_loc a void* ->
    fntbl_entry f impl_Py_TYPE -∗
    reads_ptr (a ↦ val_of_loc p ∗ object_type p t) (receiver_type f a) t.
  Proof.
    intros Ha. iIntros "#Hfn !>" (Φ) "[Ha Hobj] HΦ".
    iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local a p Ha) as "#Hlocal".
    iPoseProof (read_cast with "Hlocal") as "#Hcast".
    iApply ("Hcast" with "Ha"). iIntros "Ha".
    iPoseProof (wp_Py_TYPE _ p t with "Hfn") as "#Htype".
    iApply ("Htype" with "Hobj"). iIntros "Hobj". iApply "HΦ". iFrame.
  Qed.
End TypeAccess.

Section Protocol.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable capabilities : W -> O -> capability -> bool.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  (* Opening a view lends only the fields inspected by this check. The
     caller retains its object and its original (possibly pending) error. *)
  Definition check_access (view : loc -> (capability -> bool) -> iProp Σ) : iProp Σ :=
    (□ ∀ p o w err, receiver p o -∗ runtime w err -∗
      view p (capabilities w o) ∗
      (view p (capabilities w o) -∗ receiver p o ∗ runtime w err))%I.

  Lemma implement_check view check api :
    check_access view -∗
    (□ ∀ p has, reads_flag (view p has) (call_ptr api p) (supports check has)) -∗
    check_spec capabilities runtime receiver check api.
  Proof.
    iIntros "#Hopen #Hcheck !>" (p o w err) "Hp Hw".
    iDestruct ("Hopen" with "Hp Hw") as "[Hview Hclose]".
    iApply ("Hcheck" with "Hview"). iIntros (v Hv) "Hview".
    iSplitR; last by iApply "Hclose". iPureIntro.
    by destruct (supports check (capabilities w o)).
  Qed.
End Protocol.
