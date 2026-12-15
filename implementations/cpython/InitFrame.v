From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Stack Branch Indexed.
From SnakeEyes.CPython Require Import Fields ReferenceWrappers GCHeader InitCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record init_env := InitEnv {
  header_code : header_env;
  init_fixed : loc;
  init_variable : loc;
  set_size : loc;
  report_oom : loc
}.

Definition item_arg := option (val * Z).
Definition item_count (i : item_arg) := snd <$> i.
Definition has_count (i : item_arg) :=
  match i with Some (v, n) => val_to_Z v i64 = Some n | None => True end.
Definition init_worker d (i : item_arg) :=
  if i is Some _ then init_variable d else init_fixed d.
Definition init_body d (i : item_arg) :=
  if i is Some _ then impl_PyObject_InitVar (report_oom d) (init_variable d)
  else impl_PyObject_Init (report_oom d) (init_fixed d).

Local Open Scope list_scope.
Definition init_call (api : loc) (v : val) (h : loc) (i : item_arg) :=
  Call (Val api) ([Val v;Val h] ++ if i is Some z then [Val z.1] else []).
Definition init_parameters (name : var_name) (i : item_arg) :=
  [("op", void*);(name, void*)] ++ if i is Some _ then [("size", it_layout i64)] else [].
Definition init_blocks fn name (i : item_arg) (a b c : loc) :=
  subst_stmt ([("op", val_of_loc a);(name,val_of_loc b)] ++
    if i is Some _ then [("size",val_of_loc c)] else []) <$> f_code fn.

Lemma init_helpers d :
  struct__object = GCNewCode.struct__object /\
  impl_Py_SET_TYPE = GCNewCode.impl_Py_SET_TYPE /\
  impl__PyObject_Init (retain_type d) (set_type d) (new_ref d) = initialize_body d /\
  ly_size struct_varobject = 24%nat /\
  offset_of (sl_members struct_varobject) "ob_size" = Some 16%nat.
Proof. split; first by apply struct_layout_eq. done. Qed.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition count_local (i : item_arg) c : iProp Σ :=
    match i with
    | Some (v, _) => ⌜has_layout_loc c (it_layout i64)⌝ ∗ c ↦ v
    | None => emp
    end%I.

  Definition init_post_frame (i : item_arg) a b c (Φ : val -> iProp Σ) r :=
    (a ↦|void*| ∗ b ↦|void*| ∗
      (if i is Some _ then c ↦|it_layout i64| else emp) ∗ Φ r)%I.

  Lemma forget_count i c :
    has_count i -> count_local i c -∗ if i is Some _ then (c ↦|it_layout i64|)%I else emp%I.
  Proof.
    destruct i as [[v n]|]; last by iIntros (_) "_".
    iIntros (Hv) "[%Hc Hc]". by iApply (forget_int _ _ _ _ Hc Hv with "Hc").
  Qed.

  Lemma wp_init_frame name fn api v p h i (Φ : val -> iProp Σ) :
    f_args fn = init_parameters name i -> f_local_vars fn = [] -> f_init fn = "#0" ->
    val_to_loc v = Some p -> has_count i ->
    fntbl_entry api fn -∗
    (∀ a b c, ⌜has_layout_loc a void*⌝ -∗ ⌜has_layout_loc b void*⌝ -∗
       a ↦ v -∗ b ↦ val_of_loc h -∗ count_local i c -∗
       WPs Goto "#0" {{ init_blocks fn name i a b c, init_post_frame i a b c Φ }}) -∗
    WP init_call api v h i {{ Φ }}.
  Proof.
    iIntros (Hargs Hlocals Hinit Hv Hi) "Hfn Hnext".
    have Hlen := val_to_loc_length _ (ex_intro _ _ Hv).
    destruct i as [[u n]|].
    - iApply (wp_call (val_of_loc api) [v;val_of_loc h;u] with "Hfn").
      + apply val_to_of_loc.
      + rewrite Hargs. constructor; first done. constructor; first apply val_of_loc_n_length.
        constructor; [exact (val_to_Z_length _ _ _ Hi)|constructor].
      + rewrite Hargs Hlocals Hinit. iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
        iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
        inversion Hlayout as [|a ? rest ? Ha Hrest]; subst.
        inversion Hrest as [|b ? tail ? Hb Htail]; subst.
        inversion Htail as [|c ? last ? Hc Hlast]; subst. inversion Hlast; subst. simpl.
        iDestruct "Hargs" as "(Ha & Hb & Hc & _)".
        iExists (init_post_frame (Some (u,n)) a b c Φ). iSplitL.
        * iApply ("Hnext" with "[] [] Ha Hb [Hc]"); try done. by iFrame.
        * iIntros (r) "(Ha & Hb & Hc & HΦ)". by iFrame.
    - iApply (wp_call (val_of_loc api) [v;val_of_loc h] with "Hfn").
      + apply val_to_of_loc.
      + rewrite Hargs. constructor; first done. constructor; [apply val_of_loc_n_length|constructor].
      + rewrite Hargs Hlocals Hinit. iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
        iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
        inversion Hlayout as [|a ? rest ? Ha Hrest]; subst.
        inversion Hrest as [|b ? tail ? Hb Htail]; subst. inversion Htail; subst. simpl.
        iDestruct "Hargs" as "(Ha & Hb & _)".
        iExists (init_post_frame None a b NULL_loc Φ). iSplitL.
        * iApply ("Hnext" with "[] [] Ha Hb []"); done.
        * iIntros (r) "(Ha & Hb & _ & HΦ)". by iFrame.
  Qed.
End Frame.
