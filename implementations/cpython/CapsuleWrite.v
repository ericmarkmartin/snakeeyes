From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Branch Stack StackPair.
From SnakeEyes.CPython Require Import Fields SizeDispatch TruthDispatch Probe TypeChecks
  FeatureSizes SetSize CFunctionClass ReserveCells CapsuleCode CapsuleCheck CapsuleRead.

Local Open Scope string_scope.

Definition cap_setter field msg check :=
  match field with
  | CapName => impl_PyCapsule_SetName
  | CapDestructor => impl_PyCapsule_SetDestructor
  | CapContext => impl_PyCapsule_SetContext
  end msg check.

Definition cap_setter_graph field (msg check : loc) : function := {|
  f_args := [("op", void*); (cap_attr_name field, void*)];
  f_local_vars := [("capsule", void*)]; f_init := "#0";
  f_code := (
    <[ "#0" :=
      if{IntOp i32, Some "#1"}:
        negative_test (type_test check msg (use{PtrOp} "op"))
      then Goto "#2" else Goto "#3"
    ]> $
    <[ "#1" :=
      "capsule" <-{ PtrOp } UnOp (CastOp PtrOp) PtrOp (use{PtrOp} "op") ;
      (!{PtrOp} "capsule") at{struct_capsule} (cap_attr_name field) <-{ PtrOp }
        use{PtrOp} (cap_attr_name field) ;
      Return (i2v 0 i32)
    ]> $
    <[ "#2" := Return (UnOp NegOp (IntOp i32) (i2v 1 i32)) ]> $
    <[ "#3" := Goto "#1" ]> $∅)%E
|}.

Lemma cap_setter_shape field msg check :
  cap_setter field msg check = cap_setter_graph field msg check.
Proof. by destruct field. Qed.

Section Write.
  Context `{!refinedcG Σ}.

  (* Evaluate the source before resolving the destination, as in
     Caesium's assignment semantics. Retain the entire new word. *)
  Lemma wps_capsule_arg m p name b new s blocks Φ :
    is_Some (index_of (sl_members struct_capsule) name) ->
    has_layout_loc m void* -> has_layout_loc b void* ->
    loc_in_bounds p (ly_size struct_capsule) -∗
    m ↦ val_of_loc p -∗ b ↦ val_of_loc new -∗ (p at{struct_capsule}ₗ name) ↦|void*| -∗
    (m ↦ val_of_loc p -∗ b ↦ val_of_loc new -∗ cap_word OwnCapsule p name new -∗
      WPs s {{ blocks, Φ }}) -∗
    WPs (((!{PtrOp} (Val m)) at{struct_capsule} name) <-{PtrOp}
      (use{PtrOp} (Val b)); s) {{ blocks, Φ }}.
  Proof.
    iIntros (Hname Hm Hb) "#Hp Hm Hb Hspace Hnext".
    wps_bind. iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iPoseProof (read_local_member m p _ _ Hm Hname with "Hp") as "#Hdest".
    iApply (wps_word with "Hdest Hm Hspace"). iIntros "Hm Hword".
    by iApply ("Hnext" with "Hm Hb [$Hp $Hword]").
  Qed.

  (* The three nullable setters have no callback or cleanup on the
     overwritten address. Ownership of its pointee remains external. *)
  Theorem wp_cap_setter mode e api field msg p payload old new :
    fntbl_entry api (cap_setter field msg (cap_check e)) -∗ capsule_checks e -∗
    legal_at mode e p payload -∗ cap_word OwnCapsule p (cap_attr_name field) old -∗
    WP call_pair api p new {{ v, ⌜v = i2v 0 i32⌝ ∗ legal_at mode e p payload ∗
      cap_word OwnCapsule p (cap_attr_name field) new }}.
  Proof.
    rewrite cap_setter_shape.
    iIntros "Hapi #Hcheck Hlegal [#Hp Hfield]".
    iApply (wp_pair_local void* "op" (cap_attr_name field) "capsule" with "Hapi"); [done|done|done|].
    iIntros (a b m Ha Hb) "Ha Hb Hm". cap_pair_jump.
    wps_bind. iPoseProof (read_cap_guard_at mode e a p payload msg Ha with "Hcheck") as "#Hguard".
    iApply ("Hguard" with "[$Ha $Hlegal]"). iIntros (v Hv) "[Ha Hlegal]".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv). cap_pair_jump. cap_pair_jump.
    wps_bind. iPoseProof (read_local a p Ha) as "#Hlocal".
    iPoseProof (read_cast with "Hlocal") as "#Hcast".
    iApply ("Hcast" with "Ha"). iIntros "Ha".
    have Htmp : bool_decide (cap_attr_name field = "capsule") = false by destruct field.
    have Harg : bool_decide ("op" = cap_attr_name field) = false by destruct field.
    rewrite Htmp Harg /= bool_decide_true //=.
    iApply (wps_store _ _ _ PtrOp with "Hm"); first apply val_of_loc_n_length.
    iIntros (Hm) "Hm".
    iPoseProof (forget_word with "Hfield") as "Hfield".
    iApply (wps_capsule_arg m p (cap_attr_name field) b new _ _ _
      ltac:(destruct field; by eexists) Hm Hb with "Hp Hm Hb Hfield").
    iIntros "Hm Hb Hfield". iApply wps_return.
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iSplitL "Hb"; first by iApply (forget_pointer with "Hb").
    iSplitL "Hm"; first by iApply (forget_pointer with "Hm"). by iFrame.
  Qed.
End Write.
