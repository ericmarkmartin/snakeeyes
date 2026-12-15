From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Iteration.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import Fields SizeDispatch TruthOps Probe BufferMethods
  TypeError GetIterFrame GetIterCode.

Local Open Scope string_scope.

Definition gi_guard e f :=
  LogicalAnd (IntOp i32) (IntOp i32) i32
    (nonnull (use{PtrOp} (Val (gi_res f)))%E)
    (BinOp (EqOp i32) (IntOp i32) (IntOp i32) (Val (i2v 0 i32))
      (Call (Val (gi_check e)) [(use{PtrOp} (Val (gi_res f)))%E])).

Definition gi_validate e k f :=
  IfS (IntOp i32) (Some (gi_label k "#6" "#2")) (gi_guard e f)
    (Goto (gi_label k "#7" "#3")) (Goto (gi_label k "#11" "#7")).

Definition gi_invoke e k f :=
  (Val (gi_res f) <-{PtrOp} Call (use{PtrOp} (Val (gi_slot f)))
    [@{expr} use{PtrOp} (Val (gi_obj f))]; gi_validate e k f)%E.

Definition gi_path e k f (target : option addr) :=
  match target with Some _ => gi_invoke e k f | None => Goto (gi_label k "#1" "#8") end.

Definition gi_async f :=
  (use{PtrOp} ((!{PtrOp} (Val (gi_t f))) at{struct__typeobject} "tp_as_async"))%E.

Definition gi_pick k f :=
  match k with
  | Synchronous =>
      (Val (gi_slot f) <-{PtrOp}
          use{PtrOp} ((!{PtrOp} (Val (gi_t f))) at{struct__typeobject} "tp_iter");
       IfS (IntOp i32) None (BinOp (EqOp i32) PtrOp PtrOp (use{PtrOp} (Val (gi_slot f))) NULL_loc)
         (Goto "#1") (Goto "#5"))%E
  | Asynchronous =>
      IfS (IntOp i32) (Some "#1")
        (missing_method struct_asynchronous "am_aiter" (gi_async f)) (Goto "#8") (Goto "#9")
  end.

Section Branches.
  Context `{!refinedcG Σ}.

  Definition gi_slot_fields k t table target : iProp Σ :=
    match k with
    | Synchronous => ptr_field t struct__typeobject "tp_iter" (pointer target)
    | Asynchronous => (ptr_field t struct__typeobject "tp_as_async" table ∗
        nullable_method table struct_asynchronous "am_aiter" target)%I
    end.

  Definition gi_fields k p t table target : iProp Σ :=
    (object_type p t ∗ gi_slot_fields k t table target)%I.

  Definition gi_chosen f (target : option addr) : iProp Σ :=
    match target with
    | None => gi_slot f ↦|void*|
    | Some slot => ⌜has_layout_loc (gi_slot f) void*⌝ ∗ gi_slot f ↦ val_of_loc (fn_loc slot)
    end%I.

  Lemma wps_sync_slot e f t table target Φ :
    has_layout_loc (gi_t f) void* -> gi_t f ↦ val_of_loc t -∗ gi_slot f ↦|void*| -∗
    gi_slot_fields Synchronous t table target -∗
    (gi_t f ↦|void*| -∗ gi_chosen f target -∗ gi_slot_fields Synchronous t table target -∗
      WPs gi_path e Synchronous f target {{gi_blocks e Synchronous f, Φ}}) -∗
    WPs gi_pick Synchronous f {{gi_blocks e Synchronous f, Φ}}.
  Proof.
    iIntros (Ht) "Ht Hslot Hfield Hnext".
    iPoseProof (read_local _ t Ht) as "#Hlocal".
    iPoseProof (read_field _ _ _ struct__typeobject "tp_iter" (pointer target)
      ltac:(by eexists) with "Hlocal") as "#Hread".
    rewrite /gi_pick. wps_bind.
    iApply ("Hread" with "[$Ht $Hfield]"). iIntros "[Ht Hfield]".
    iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht".
    iApply (wps_store _ _ _ PtrOp with "Hslot"); first apply val_of_loc_n_length.
    iIntros (Hslot) "Hslot". wps_bind. wp_bind.
    iApply (wp_ptr_local _ _ _ Hslot with "Hslot"). iIntros "Hslot".
    iApply (wp_pointer_null with "[]").
    { destruct target; first by rewrite /pointer /wp_if_precond /fn_loc.
      iApply wp_if_precond_null. }
    destruct target as [slot|].
    - rewrite bool_decide_false; last by discriminate.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      iApply (wps_goto _ _ _ (gi_invoke e Synchronous f)); first done. iNext.
      by iApply ("Hnext" with "Ht [$Hslot] Hfield").
    - rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iPoseProof (forget_pointer _ _ Hslot with "Hslot") as "Hslot".
      by iApply ("Hnext" with "Ht Hslot Hfield").
  Qed.

  Lemma wps_async_slot e f t table target Φ :
    has_layout_loc (gi_t f) void* -> gi_t f ↦ val_of_loc t -∗ gi_slot f ↦|void*| -∗
    gi_slot_fields Asynchronous t table target -∗
    (gi_t f ↦|void*| -∗ gi_chosen f target -∗ gi_slot_fields Asynchronous t table target -∗
      WPs gi_path e Asynchronous f target {{gi_blocks e Asynchronous f, Φ}}) -∗
    WPs gi_pick Asynchronous f {{gi_blocks e Asynchronous f, Φ}}.
  Proof.
    iIntros (Ht) "Ht Hslot [Htable Hfield] Hnext".
    iPoseProof (read_local _ t Ht) as "#Hlocal".
    iPoseProof (read_field _ _ _ struct__typeobject "tp_as_async" table
      ltac:(by eexists) with "Hlocal") as "#Hread".
    rewrite /gi_pick. wps_bind.
    iApply (wp_missing_method _ _ _ struct_asynchronous "am_aiter" target _ ltac:(by eexists)
      with "Hread [$Ht $Htable] Hfield"). iIntros "[Ht Htable] Hfield".
    destruct target as [slot|].
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      iApply (wps_goto _ _ _ (Goto "#1")); first done. iNext.
      iApply (wps_goto _ _ _ (Val (gi_slot f) <-{PtrOp}
        use{PtrOp} ((gi_async f) at{struct_asynchronous} "am_aiter");
        gi_invoke e Asynchronous f)%E); first done. iNext.
      iDestruct "Hfield" as "[%Hnone|Hfield]"; first by destruct Hnone.
      iPoseProof (read_field _ _ _ struct_asynchronous "am_aiter" (fn_loc slot)
        ltac:(by eexists) with "Hread") as "#Hmethod".
      wps_bind. iApply ("Hmethod" with "[$Ht $Htable $Hfield]").
      iIntros "[[Ht Htable] Hfield]".
      iApply (wps_store _ _ _ PtrOp with "Hslot"); first apply val_of_loc_n_length.
      iIntros (Hslot) "Hslot".
      iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht".
      iApply ("Hnext" with "Ht [$Hslot] [$Htable Hfield]"); first done. by iRight.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht".
      by iApply ("Hnext" with "Ht Hslot [$Htable $Hfield]").
  Qed.

  Definition gi_ready f p target : iProp Σ :=
    (gi_obj f ↦ val_of_loc p ∗ gi_t f ↦|void*| ∗ gi_chosen f target ∗
      gi_res f ↦|void*| ∗ gi_temporaries f)%I.

  (* Snapshot only the function pointer. Both the header and the
     optional async table can be returned before invoking any code. *)
  Theorem wp_getiter_dispatch api e k p t table target Φ :
    fntbl_entry api (getiter_body e k) -∗
    fntbl_entry (te_type (gi_error e)) impl_Py_TYPE -∗ gi_fields k p t table target -∗
    (∀ f, ⌜has_layout_loc (gi_obj f) void*⌝ -∗ gi_ready f p target -∗
      gi_fields k p t table target -∗ WPs gi_path e k f target {{gi_blocks e k f, gi_post f Φ}}) -∗
    WP call_ptr api p {{Φ}}.
  Proof.
    iIntros "Hfn #Htype [Hobj Hfields] Hnext".
    iApply (wp_getiter_frame with "Hfn").
    iIntros (f Ha) "Ha (Hr & Htmp & Hslot & Ht)".
    iApply (wps_goto _ _ _ (Val (gi_t f) <-{PtrOp}
      receiver_type (te_type (gi_error e)) (gi_obj f); gi_pick k f)%E); first by destruct k.
    iNext. wps_bind.
    iApply (read_receiver_type _ _ p t Ha with "Htype [$Ha $Hobj]"). iIntros "[Ha Hobj]".
    iApply (wps_store _ _ _ PtrOp with "Ht"); first apply val_of_loc_n_length.
    iIntros (Ht) "Ht". destruct k.
    - iApply (wps_sync_slot _ _ _ _ _ _ Ht with "Ht Hslot Hfields"). iIntros "Ht Hslot Hfields".
      by iApply ("Hnext" with "[] [$Ha $Ht $Hslot $Hr $Htmp] [$Hobj $Hfields]").
    - iApply (wps_async_slot _ _ _ _ _ _ Ht with "Ht Hslot Hfields"). iIntros "Ht Hslot Hfields".
      by iApply ("Hnext" with "[] [$Ha $Ht $Hslot $Hr $Htmp] [$Hobj $Hfields]").
  Qed.
End Branches.
