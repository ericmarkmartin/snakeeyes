From iris.base_logic.lib Require Import invariants.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import MethodDef.
From SnakeEyes.Iris Require Import CFunctions.
From SnakeEyes.CAPI Require Import Stack CString MethodDef CFunctions.
From SnakeEyes.CPython Require Import Fields SequenceCheck CFunctionNewCode.

Local Open Scope string_scope.

Record method_env := MethodEnv {
  ordinary_type : loc;
  method_type : loc;
  system_error_cell : loc;
  bad_flags_text : loc;
  missing_class_text : loc;
  unexpected_class_text : loc;
  method_set_error : loc;
  gc_new : loc;
  gc_track : loc;
  method_newref : loc;
  method_xnewref : loc;
  fast_args : loc;
  fast_keywords : loc;
  method_keywords : loc;
  no_arguments : loc;
  one_argument : loc;
  method_format_error : loc;
}.

Definition method_body e := impl_PyCMethod_New (ordinary_type e) (method_type e)
  (system_error_cell e) (bad_flags_text e) (missing_class_text e) (unexpected_class_text e)
  (method_set_error e) (gc_new e) (gc_track e) (method_newref e) (method_xnewref e)
  (fast_args e) (fast_keywords e) (method_keywords e) (no_arguments e) (one_argument e)
  (method_format_error e).

Definition vector_entry e c :=
  match c with
  | VarArgs | VarKeywords => NULL_loc
  | FastArgs => fast_args e
  | FastKeywords => fast_keywords e
  | DefiningClass => method_keywords e
  | NoArgs => no_arguments e
  | OneArg => one_argument e
  end.

Definition allocation_type e c := if c is DefiningClass then method_type e else ordinary_type e.

Record method_args := MethodArgs {
  arg_def : loc;
  arg_self : loc;
  arg_module : loc;
  arg_class : loc;
}.

Record method_frame := MethodFrame {
  parameters : method_args;
  temporary_method : loc;
  temporary_function : loc;
  temporary_vector : loc;
}.

Definition method_layout frame :=
  let a := parameters frame in
  has_layout_loc (arg_def a) void* /\ has_layout_loc (arg_self a) void* /\
  has_layout_loc (arg_module a) void* /\ has_layout_loc (arg_class a) void*.

Definition method_blocks e frame :=
  let a := parameters frame in
  subst_stmt [("ml", val_of_loc (arg_def a)); ("self", val_of_loc (arg_self a));
    ("module", val_of_loc (arg_module a)); ("cls", val_of_loc (arg_class a));
    ("om", val_of_loc (temporary_method frame)); ("op", val_of_loc (temporary_function frame));
    ("vectorcall", val_of_loc (temporary_vector frame))] <$> f_code (method_body e).

Ltac method_jump :=
  iApply wps_goto;
    [rewrite /method_blocks lookup_fmap /method_body;
     cbn [impl_PyCMethod_New f_code];
     repeat (rewrite lookup_insert_ne; last by discriminate); rewrite lookup_insert; done
    |iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition method_parameters frame a : iProp Σ :=
    let params := parameters frame in
    (arg_def params ↦ val_of_loc (arg_def a) ∗ arg_self params ↦ val_of_loc (arg_self a) ∗
     arg_module params ↦ val_of_loc (arg_module a) ∗ arg_class params ↦ val_of_loc (arg_class a))%I.

  Definition temporary (l : loc) (value : option loc) : iProp Σ :=
    match value with
    | Some p => (⌜has_layout_loc l void*⌝ ∗ l ↦ val_of_loc p)%I
    | None => (l ↦|void*|)%I
    end.

  Definition method_stack frame a om op vector : iProp Σ :=
    (method_parameters frame a ∗ temporary (temporary_method frame) om ∗
     temporary (temporary_function frame) op ∗ temporary (temporary_vector frame) vector)%I.

  Definition method_post frame (Φ : val -> iProp Σ) v : iProp Σ :=
    let a := parameters frame in
    (arg_def a ↦|void*| ∗ arg_self a ↦|void*| ∗ arg_module a ↦|void*| ∗
     arg_class a ↦|void*| ∗ temporary_method frame ↦|void*| ∗
     temporary_function frame ↦|void*| ∗ temporary_vector frame ↦|void*| ∗ Φ v)%I.

  Lemma forget_temporary l value : temporary l value -∗ l ↦|void*|.
  Proof.
    destruct value; last by iIntros "$".
    iIntros "[%Hl Hl]". by iApply (forget_pointer with "Hl").
  Qed.

  Lemma finish_method frame a om op vector Φ v :
    method_layout frame -> method_stack frame a om op vector -∗ Φ v -∗ method_post frame Φ v.
  Proof.
    iIntros ((Ha & Hb & Hc & Hd)) "((Ha & Hb & Hc & Hd) & Hom & Hop & Hvec) HΦ".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
    iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc".
    iPoseProof (forget_pointer _ _ Hd with "Hd") as "Hd".
    iPoseProof (forget_temporary with "Hom") as "Hom".
    iPoseProof (forget_temporary with "Hop") as "Hop".
    iPoseProof (forget_temporary with "Hvec") as "Hvec". by iFrame.
  Qed.

  Context {Fn : Type}.
  Variable N : namespace.
  Variable address : Fn -> loc.
  Variable code : method_def Fn -> iProp Σ.

  Definition method_name_cell ml (d : method_def Fn) : iProp Σ :=
    (∃ name q, ptr_field ml struct_methoddef "ml_name" name ∗
      cstring_fraction name q (method_name d))%I.

  Definition method_flags_cell ml (d : method_def Fn) :=
    int_field ml struct_methoddef "ml_flags" i32 (method_flags d).

  Lemma wp_method_frame e api a d (Φ : val -> iProp Σ) :
    fntbl_entry api (method_body e) -∗ method_entry N address code (arg_def a) d -∗
    (∀ frame, ⌜method_layout frame⌝ -∗ method_stack frame a None None None -∗
       method_name_cell (arg_def a) d -∗ method_flags_cell (arg_def a) d -∗
       WPs Goto "#0" {{ method_blocks e frame, method_post frame Φ }}) -∗
    WP creation_call WithClass api (arg_def a,arg_self a,arg_module a,arg_class a) {{ Φ }}.
  Proof.
    iIntros "Hapi #Hentry Hbody".
    iMod (read_method with "Hentry") as (q) "[Hfields _]".
    have Hargs : f_args (method_body e) =
      [("ml",void*);("self",void*);("module",void*);("cls",void*)] by done.
    have Hlocals : f_local_vars (method_body e) =
      [("om",void*);("op",void*);("vectorcall",void*)] by done.
    have Hinit : f_init (method_body e) = "#0" by done.
    iApply (wp_call (val_of_loc api) [val_of_loc (arg_def a);val_of_loc (arg_self a);
      val_of_loc (arg_module a);val_of_loc (arg_class a)] with "Hapi").
    - apply val_to_of_loc.
    - rewrite Hargs. do 4 (constructor; first apply val_of_loc_n_length). constructor.
    - rewrite Hargs Hlocals Hinit. iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|u ? l1 ? Hu H1]; subst.
      inversion H1 as [|v ? l2 ? Hv H2]; subst.
      inversion H2 as [|w ? l3 ? Hw H3]; subst.
      inversion H3 as [|x ? l4 ? Hx H4]; subst. inversion H4; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|om [|op [|vec [|? ?]]]]; try discriminate.
      iDestruct "Hargs" as "(Hu & Hv & Hw & Hx & _)".
      iDestruct "Hlocals" as "(Hom & Hop & Hvec & _)".
      iDestruct "Hfields" as (name doc _) "(#Hb & [%Hname Hname] & Htext & _ & Hi & _)".
      iDestruct "Hi" as (iv [Halign Hi]) "Hi".
      set frame := MethodFrame (MethodArgs u v w x) om op vec.
      iExists (method_post frame Φ). iSplitL.
      + iApply ("Hbody" $! frame with "[] [$Hu $Hv $Hw $Hx $Hom $Hop $Hvec] [Hname Htext] [Hi]").
        * iPureIntro. by repeat split.
        * iExists name, q. iFrame "Htext Hb". rewrite /GetMemberLoc /= shift_loc_0.
          iSplit; first done. by iExists q.
        * iFrame "Hb". iSplit; first done. iExists q, iv. by iFrame.
      + iIntros (r) "(Hu & Hv & Hw & Hx & Hom & Hop & Hvec & HΦ)". simpl. by iFrame.
  Qed.
End Frame.
