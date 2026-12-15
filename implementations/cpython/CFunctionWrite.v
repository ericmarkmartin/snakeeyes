From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import MethodDef CFunctions.
From SnakeEyes.CAPI Require Import Unary Reference Stack.
From SnakeEyes.CPython Require Import Fields SizeDispatch ReferenceCode ReferenceWrappers Retain BufferFillOwner
  CFunctionNewCode CFunctionFrame CFunctionStorage.

Local Open Scope string_scope.

Local Tactic Notation "focus_store" ident(id) :=
  lazymatch goal with
  | |- context [lang.Assign _ _ _ _ ?rest] => set id := rest
  end.

Section Write.
  Context `{!refinedcG Σ}.

  Lemma wps_method_store blocks Φ l p (sl : struct_layout) name addr target (v : val) s :
    has_layout_loc l void* -> is_Some (index_of (sl_members sl) name) ->
    p at{sl}ₗ name = addr -> v = val_of_loc target ->
    loc_in_bounds p (ly_size sl) -∗ l ↦ val_of_loc p -∗ addr ↦|void*| -∗
    (l ↦ val_of_loc p -∗ temporary addr (Some target) -∗ WPs s {{ blocks, Φ }}) -∗
    WPs (((use{PtrOp} (Val l)) at{sl} name) <-{PtrOp} Val v; s) {{ blocks, Φ }}.
  Proof.
    iIntros (Hl Hname Hoffset Hv) "#Hp Hl Haddr Hnext". wps_bind. wp_bind.
    iApply (wp_ptr_local _ _ _ Hl with "Hl"). iIntros "Hl".
    iApply (wp_get_member _ _ p sl with "Hp"); [apply val_to_of_loc|done|].
    iNext. rewrite Hoffset Hv. iApply (wps_store _ _ _ PtrOp with "Haddr"); first apply val_of_loc_n_length.
    iIntros (Haddr) "Haddr". by iApply ("Hnext" with "Hl [$Haddr]").
  Qed.

  Context {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver edge : loc -> O -> iProp Σ.

  Definition class_clone e : iProp Σ :=
    (□ ∀ h x w, live_argument receiver h (Some x) -∗ runtime w None -∗
      WP call_ptr (method_newref e) h {{ v, ⌜v = val_of_loc h⌝ ∗
        live_argument receiver h (Some x) ∗ live_argument edge h (Some x) ∗ runtime w None }})%I.

  Lemma method_clones e xinc inc :
    fntbl_entry (method_xnewref e) (impl__Py_XNewRef xinc) -∗
    fntbl_entry (method_newref e) (impl__Py_NewRef inc) -∗
    fntbl_entry xinc (impl_Py_XINCREF inc) -∗ fntbl_entry inc impl_Py_INCREF -∗
    argument_counts runtime receiver edge -∗
    class_clone e ∗ owner_clone runtime receiver edge (method_xnewref e).
  Proof.
    iIntros "#Hx #Hn #Hxinc #Hinc #Hcounts". iSplit; last by iApply (clone_counts with "Hx Hxinc Hinc Hcounts").
    iIntros "!>" (h x w) "[%Hnz Hobj] Hw".
    iApply (wp_reference_inline _ _ _ _ _ (val_to_of_loc h) with "Hn"). iApply (wp_retain with "Hinc").
    iApply (can_retain_mono with "(Hcounts [] Hobj Hw)"); first done.
    iIntros "(Hobj & Howned & Hw)". by iFrame.
  Qed.

  Context {Fn : Type}.
  Variable m : function_model W O Fn E.
  Variable untracked tracked : W -> convention -> loc -> iProp Σ.

  Lemma wps_write_function e frame a b c om (p : loc) w :
    method_layout frame -> method_check b = Accepted c -> p.2 ≠ 0 ->
    owner_clone runtime receiver edge (method_xnewref e) -∗
    track_storage runtime untracked tracked e -∗
    method_stack frame a om (Some p) (Some (vector_entry e c)) -∗
    method_inputs receiver a b -∗ live_argument edge (arg_class a) (defining_class b) -∗
    object_type p (allocation_type e c) -∗ blank_fields p -∗
    class_field c p (Some (arg_class a)) -∗ untracked w c p -∗ runtime w None -∗
    WPs Goto "#2" {{ method_blocks e frame, method_post frame
      (constructor_result m runtime receiver edge tracked e a b w) }}.
  Proof.
    iIntros (Hl Hcheck Hnz) "#Hclone #Htrack
      ((Hd & Hs & Hm & Hc) & Hom & [%Hop Hop] & [%Hv Hv])
      (Hself & Hmodule & Hcls) Howned Htype (#Hb & Hdef & Hstore & Hmod & Hweak & Hvec)
      Hclass Hgc Hw".
    pose proof Hl as (Hd & Hs & Hm & _).
    method_jump. focus_store tail.
    iApply (wps_method_store _ _ _ p struct_cfunction "m_weakreflist" (p +ₗ 40)
      NULL_loc _ _ Hop with "Hb Hop Hweak"); [by eexists|done|done|].
    iIntros "Hop Hweak". subst tail. focus_store tail. wps_bind.
    iApply (wp_ptr_local _ _ _ Hd with "Hd"). iIntros "Hd".
    iApply (wps_method_store _ _ _ p struct_cfunction "m_ml" (p +ₗ 16)
      (arg_def a) _ _ Hop with "Hb Hop Hdef"); [by eexists|done|done|].
    iIntros "Hop Hdef". subst tail. focus_store tail. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local _ (arg_self a) Hs) as "#Hlocal".
    iPoseProof (read_cast with "Hlocal") as "#Hcast".
    iApply ("Hcast" with "Hs"). iIntros "Hs".
    iApply (wp_wand with "(Hclone Hself Hw)"). iIntros (v) "(-> & Hself & Hsown & Hw)".
    iApply (wps_method_store _ _ _ p struct_cfunction "m_self" (p +ₗ 24)
      (arg_self a) _ _ Hop with "Hb Hop Hstore"); [by eexists|done|done|].
    iIntros "Hop Hstore". subst tail. focus_store tail. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local _ (arg_module a) Hm) as "#Hlocal2".
    iPoseProof (read_cast with "Hlocal2") as "#Hcast2".
    iApply ("Hcast2" with "Hm"). iIntros "Hm".
    iApply (wp_wand with "(Hclone Hmodule Hw)"). iIntros (v) "(-> & Hmodule & Hmown & Hw)".
    iApply (wps_method_store _ _ _ p struct_cfunction "m_module" (p +ₗ 32)
      (arg_module a) _ _ Hop with "Hb Hop Hmod"); [by eexists|done|done|].
    iIntros "Hop Hmod". subst tail. focus_store tail. wps_bind.
    iApply (wp_ptr_local _ _ _ Hv with "Hv"). iIntros "Hv".
    iApply (wps_method_store _ _ _ p struct_cfunction "vectorcall" (p +ₗ 48)
      (vector_entry e c) _ _ Hop with "Hb Hop Hvec"); [by eexists|done|done|].
    iIntros "Hop Hvec". subst tail.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local _ p Hop) as "#Hptr". iPoseProof (read_cast with "Hptr") as "#Hcast3".
    iApply ("Hcast3" with "Hop"). iIntros "Hop".
    iApply (wp_wand with "(Htrack Hgc Hw)"). iIntros (v) "[Hgc Hw]".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    wps_bind. iApply ("Hcast3" with "Hop"). iIntros "Hop". iApply wps_return.
    iApply (finish_method _ a om (Some p) (Some (vector_entry e c)) _ _ Hl
      with "[$Hd $Hs $Hm $Hc $Hom $Hop $Hv]"); first done.
    iFrame "Hself Hmodule Hcls". iRight. iExists p, c.
    iFrame "Hb Hgc Hw Htype Hclass Hsown Hmown Howned Hweak Hdef Hstore Hmod Hvec". done.
  Qed.
End Write.
