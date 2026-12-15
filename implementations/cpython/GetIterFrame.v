From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Iteration.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import TypeError GetIterCode.

Local Open Scope string_scope.

(* Parameterize the common invocation and validation tail by its
   actual labels, slot check and the two messages for this kind. *)
Record getiter_symbols := {
  gi_error : type_error_symbols;
  gi_missing : loc;
  gi_bad : loc;
  gi_check : loc;
  gi_new : loc;
  gi_seqcheck : loc;
  gi_decref : loc;
  gi_diagnose : loc
}.

Definition getiter_body e k :=
  match k with
  | Synchronous => impl_PyObject_GetIter (te_class (gi_error e)) (gi_bad e) (gi_missing e)
      (gi_check e) (gi_new e) (gi_seqcheck e) (gi_decref e) (te_type (gi_error e))
      (te_report (gi_error e)) (gi_diagnose e)
  | Asynchronous => impl_PyObject_GetAIter (te_class (gi_error e)) (gi_bad e) (gi_missing e)
      (gi_check e) (gi_decref e) (te_type (gi_error e)) (te_report (gi_error e)) (gi_diagnose e)
  end.

Definition gi_label (k : iteration_kind) (sync async : label) :=
  match k with Synchronous => sync | Asynchronous => async end.

Record getiter_frame := GetIterFrame {
  gi_obj : loc;
  gi_res : loc;
  gi_old : loc;
  gi_slot : loc;
  gi_dst : loc;
  gi_t : loc
}.

Definition gi_frame k a b c d l m :=
  match k with
  | Synchronous => GetIterFrame a b c d l m
  | Asynchronous => GetIterFrame a m b c d l
  end.

Definition gi_blocks e k f :=
  let saved := [("_tmp_old_dst", val_of_loc (gi_old f)); ("f", val_of_loc (gi_slot f));
                ("_tmp_dst_ptr", val_of_loc (gi_dst f)); ("t", val_of_loc (gi_t f))] in
  let vars := match k with
              | Synchronous => ("res", val_of_loc (gi_res f)) :: saved
              | Asynchronous => List.app saved [("it", val_of_loc (gi_res f))]
              end in
  subst_stmt (("o", val_of_loc (gi_obj f)) :: vars) <$> f_code (getiter_body e k).

Section Frame.
  Context `{!refinedcG Σ}.

  Definition gi_temporaries f : iProp Σ :=
    (gi_old f ↦|void*| ∗ gi_dst f ↦|void*|)%I.

  Definition gi_locals f : iProp Σ :=
    (gi_res f ↦|void*| ∗ gi_temporaries f ∗ gi_slot f ↦|void*| ∗ gi_t f ↦|void*|)%I.

  Definition gi_post f (Φ : val -> iProp Σ) r : iProp Σ :=
    (gi_obj f ↦|void*| ∗ gi_locals f ∗ Φ r)%I.

  Lemma wp_getiter_frame e k api p Φ :
    fntbl_entry api (getiter_body e k) -∗
    (∀ f, ⌜has_layout_loc (gi_obj f) void*⌝ -∗ gi_obj f ↦ val_of_loc p -∗ gi_locals f -∗
      WPs Goto "#0" {{gi_blocks e k f, gi_post f Φ}}) -∗
    WP call_ptr api p {{Φ}}.
  Proof.
    iIntros "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [val_of_loc p] with "Hfn").
    - apply val_to_of_loc.
    - destruct k; constructor; [apply val_of_loc_n_length|constructor|apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      have Hargs : f_args (getiter_body e k) = [("o", void*)] by destruct k.
      rewrite Hargs in Hlayout. inversion Hlayout as [|a ? xs ? Ha Hxs]; subst. inversion Hxs; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      have Hcount : length locals = 5%nat by destruct k; simpl in Hlen; lia.
      destruct locals as [|b [|c [|d [|l [|m [|? ?]]]]]]; try discriminate.
      iExists (gi_post (gi_frame k a b c d l m) Φ). iSplitL.
      + destruct k; iDestruct "Hargs" as "[Ha _]";
          iDestruct "Hlocals" as "(Hb & Hc & Hd & Hl & Hm & _)".
        * by iApply ("Hbody" $! (gi_frame Synchronous a b c d l m) with "[] Ha [$Hb $Hc $Hd $Hl $Hm]").
        * by iApply ("Hbody" $! (gi_frame Asynchronous a b c d l m) with "[] Ha [$Hb $Hc $Hd $Hl $Hm]").
      + iIntros (v) "(Ha & (Hr & [Ho Hl] & Hf & Ht) & Hpost)". destruct k; simpl; by iFrame.
  Qed.
End Frame.
