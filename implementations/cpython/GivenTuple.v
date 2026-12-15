From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Errors.
From SnakeEyes.CAPI Require Import Unary Binary.
From SnakeEyes.CPython Require Import Fields Probe ContainerCode Payload FeatureSizes
  TypeOps GivenFields GivenDispatch GivenLoop.

Local Open Scope string_scope.

Record group_symbols := {
  group_var_size : loc;
  group_filename : loc;
  group_bad_call : loc;
}.

Section Tuple.
  Context `{!refinedcG Σ}.

  Definition group_entries env lib : iProp Σ :=
    (fntbl_entry (group_var_size lib) impl_Py_SIZE ∗
      fntbl_entry (given_tuple_size env)
        (impl_PyTuple_Size (group_filename lib) (given_flag env) (group_var_size lib)
          (given_type env) (group_bad_call lib)))%I.

  Definition group_size (R : iProp Σ) q n : iProp Σ :=
    (□ (R -∗ (has_feature q 26 ∗ var_size q n) ∗
      (has_feature q 26 -∗ var_size q n -∗ R)))%I.

  Lemma read_group_size env lib R q n :
    given_checks env -∗ group_entries env lib -∗ group_size R q n -∗
    reads_size R (call_ptr (given_tuple_size env) q) n.
  Proof.
    iIntros "(#Htype & #Hflag & _) [#Hsize #Htuple] #Haccess !>" (Φ) "HR HΦ".
    iDestruct ("Haccess" with "HR") as "[Hfields Hclose]".
    iPoseProof (read_PyTuple_Size _ _ _ _ _ _ q n with "Htype Hflag Hsize Htuple") as "#Hread".
    iApply ("Hread" with "Hfields"). iIntros (v Hv) "[Hfeature Hlen]".
    by iApply ("HΦ" with "[] (Hclose Hfeature Hlen)").
  Qed.

  Lemma wps_given_group env f frame p q items R (Φ : val -> iProp Σ) :
    given_layout frame ->
    reads_size R (call_ptr (given_tuple_size env) q) (Z.of_nat (length items)) -∗
    group_reads R f p q 0 items -∗ given_args frame p q -∗ given_locals frame -∗ R -∗
    (∀ v, ⌜val_to_Z v i32 = Some (bool_to_Z (existsb snd items))⌝ -∗ R -∗ Φ v) -∗
    WPs Goto "#9" {{ given_blocks env f frame, given_post frame Φ }}.
  Proof.
    iIntros (Hlayout) "#Hsize #Hreads [Ha Hb] [Hi Hn] HR HΦ".
    given_jump. wps_bind.
    iApply (wp_call_pointer _ _ _ _ (proj2 Hlayout) with "Hb"). iIntros "Hb".
    iApply ("Hsize" with "HR"). iIntros (nv Hn) "HR".
    iApply (wps_store _ _ _ (IntOp i64) with "Hn"); first exact (val_to_Z_length _ _ _ Hn).
    iIntros (Hcount) "Hn". wps_bind.
    iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wps_store _ _ _ (IntOp i64) with "Hi"); first done. iIntros (Hindex) "Hi".
    by iApply (wps_group_loop _ _ _ _ _ items (i2v 0 i64) 0 _ _ _ _
      Hlayout (conj Hindex Hcount) ltac:(done) Hn with "Hreads [$Ha $Hb] Hi Hn HR HΦ").
  Qed.
End Tuple.

Section Children.
  Context {W O E : Type}.
  Variable view : exception_view W O E.
  Variable address : O -> loc.
  Variable w : W.
  Variable cls : O.

  (* The source-level model flattens nested target tuples. The C loop
     short-circuits over one result per immediate child. *)
  Definition child_plan (children : list O) (groups : list (list O)) :=
    zip (address <$> children) (accepts view w cls <$> groups).

  Lemma child_plan_length children groups :
    Forall2 (targets view w) children groups ->
    length (child_plan children groups) = length children.
  Proof. induction 1; first done. simpl. by f_equal. Qed.

  Lemma child_plan_accepts children groups :
    Forall2 (targets view w) children groups ->
    existsb snd (child_plan children groups) = accepts view w cls (List.concat groups).
  Proof.
    induction 1; first done. simpl. rewrite IHForall2 /accepts. by rewrite existsb_app.
  Qed.

  Context `{!refinedcG Σ}.
  Variable R : iProp Σ.
  Variable f p : loc.
  Variable available : O -> Prop.

  Definition match_children : iProp Σ :=
    (□ ∀ target classes, ⌜available target⌝ -∗ ⌜targets view w target classes⌝ -∗
      reads_flag R (call_pair f p (address target)) (accepts view w cls classes))%I.

  Definition child_cells q i children : iProp Σ :=
    let cells := tuple_entries q i (address <$> children) in
    (□ (R -∗ cells ∗ (cells -∗ R)))%I.

  Lemma child_reads q i children groups :
    Forall2 (targets view w) children groups -> Forall available children ->
    match_children -∗ child_cells q i children -∗
    group_reads R f p q i (child_plan children groups).
  Proof.
    intros Htargets. revert i. induction Htargets as [|x targets_x xs groups Hx Hxs IH];
      intros i Havailable; iIntros "#Hcall #Hcells"; first done.
    inversion Havailable; subst. iSplit.
    - iIntros "!> HR". iDestruct ("Hcells" with "HR") as "[[$ Htail] Hclose]".
      iIntros "Hcell". by iApply "Hclose"; iFrame.
    - iSplit; first by iApply "Hcall".
      iApply (IH with "Hcall []"); first done. iIntros "!> HR".
      iDestruct ("Hcells" with "HR") as "[[Hcell $] Hclose]".
      iIntros "Htail". by iApply "Hclose"; iFrame.
  Qed.
End Children.
