From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Calls OperatorPhase.
From SnakeEyes.CAPI Require Import Stack CString.
From SnakeEyes.CPython Require Import Fields SizeDispatch Probe BufferRequest RichFrame
  RichModel RichTypes RichTables RichAttempt RichDispatchCode.

Local Open Scope string_scope.

Definition rd_error_text :=
  "'%s' not supported between instances of '%.100s' and '%.100s'".

Section Error.
  Context `{!refinedcG Σ}.
  Variable env : rich_symbols.

  Definition rd_type_name p cls name : iProp Σ :=
    (object_type p cls ∗ ptr_field cls struct__typeobject "tp_name" name)%I.

  Lemma read_rd_name a p cls name :
    has_layout_loc a void* -> fntbl_entry (rd_type env) impl_Py_TYPE -∗
    reads_ptr (a ↦ val_of_loc p ∗ rd_type_name p cls name)
      (rd_field_expr env a "tp_name") name.
  Proof.
    intros Ha. iIntros "#Htype !>" (Φ) "(Ha & Hobj & Hfield) Hnext".
    iPoseProof (read_receiver_type _ _ p cls Ha with "Htype") as "#Hclass".
    iPoseProof (read_field _ _ _ struct__typeobject "tp_name" name ltac:(by eexists)
      with "Hclass") as "#Hread".
    iApply ("Hread" with "[Ha Hobj Hfield]"); first by iFrame.
    iIntros "[[Ha Hobj] Hfield]". by iApply ("Hnext" with "[$Ha $Hobj $Hfield]").
  Qed.

  Definition rd_error_fields p q op exc sign tx ty left right : iProp Σ :=
    (⌜has_layout_loc (rd_type_error env) void*⌝ ∗
     (∃ fraction, rd_type_error env ↦{fraction} val_of_loc exc) ∗
     rd_name_cell env op sign ∗ rd_type_name p tx left ∗ rd_type_name q ty right ∗
     ∃ fmt sym l r xs ys,
       cstring_fraction (rd_format env) fmt (abstract_bytes rd_error_text) ∗
       cstring_fraction sign sym (abstract_bytes (rd_operator_text op)) ∗
       cstring_fraction left l xs ∗ cstring_fraction right r ys)%I.

  Context {W O E : Type}.
  Variable model : comparison_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable t : loc.

  (* This single fixed call shape is the adapter boundary. The real
     formatter receives a thread, exception, format and three strings. *)
  Definition rd_error_spec : iProp Σ :=
    (□ ∀ p q x y op w, ⌜identity_result model op x y = None⌝ -∗
      rd_pair runtime receiver p q x y w -∗ ∃ exc sign tx ty left right,
      let fields := rd_error_fields p q op exc sign tx ty left right in
      fields ∗ (fields -∗
        WP Call (Val (rd_report env)) [Val t; Val exc; Val (rd_format env); Val sign; Val left; Val right]
          {{ _, receiver p x ∗ receiver q y ∗
             ∃ e after, ⌜unsupported model op x y w e after⌝ ∗ runtime after (Some e) }}))%I.

  Lemma wps_rd_error f p q i op seen x y w :
    rd_layout f -> val_to_Z i i32 = Some (comparison_code op) ->
    identity_result model op x y = None ->
    fntbl_entry (rd_type env) impl_Py_TYPE -∗ rd_error_spec -∗
    rd_idle f t p q i seen -∗ rd_pair runtime receiver p q x y w -∗
    WPs Goto "#7" {{ rd_blocks env f,
      rd_post f (rd_answer runtime receiver owned p q x y (rd_run model op x y [] w)) }}.
  Proof.
    iIntros (Hl Hi Horder) "#Htype #Herror ((Ht & Ha & Hb & Hi) & Hr & Hc & Hf) HP".
    have [Ht [Ha [Hb [Ho _]]]] := Hl.
    iDestruct ("Herror" $! p q x y op w with "[] HP") as
      (exc sign tx ty left right) "[Hfields Hcall]"; first done.
    iDestruct "Hfields" as "(%Hcell & Hcell & Hsign & Hx & Hy & Hstrings)".
    iDestruct "Hcell" as (frac) "Hcell".
    iPoseProof (read_rd_operator env _ i op sign Ho Hi) as "#Hop".
    iPoseProof (read_rd_name _ p tx left Ha with "Htype") as "#Hleft".
    iPoseProof (read_rd_name _ q ty right Hb with "Htype") as "#Hright".
    rich_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ht with "Ht"). iIntros "Ht".
    iApply (wp_deref with "Hcell");
      [by right|apply val_to_of_loc|done|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Hcell". rewrite mem_cast_id_loc. iApply @wp_value.
    iApply ("Hop" with "[$Hi $Hsign]"). iIntros "[Hi Hsign]".
    iApply ("Hleft" with "[$Ha $Hx]"). iIntros "[Ha Hx]".
    iApply ("Hright" with "[$Hb $Hy]"). iIntros "[Hb Hy]".
    iPoseProof (rd_close f t p q i op seen Hl Hi with "[$Ht $Ha $Hb $Hi $Hr $Hc $Hf]") as "Hstack".
    iApply (wp_wand with "(Hcall [Hcell Hsign Hx Hy Hstrings])").
    { by iFrame. }
    iIntros (v) "(Hp & Hq & Hout)". iDestruct "Hout" as (e after Hunsupported) "Hw".
    iApply wps_exprs. iApply step_fupd_intro; first done. iModIntro. iApply wps_return.
    iFrame "Hstack Hp Hq". iExists (Raised e), after. iSplit.
    - iPureIntro. apply phase_empty. rewrite /Calls.fallback Horder. by exists e.
    - iFrame. iPureIntro. apply val_to_of_loc.
  Qed.
End Error.
