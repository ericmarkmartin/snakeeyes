From iris.base_logic.lib Require Import ghost_map invariants.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects ObjectTable MethodDef CFunctions FunctionStorage.
From SnakeEyes.Iris Require Import Ownership CFunctions.
From SnakeEyes.CAPI Require Import Reference MethodDef CFunctions Forward.
From SnakeEyes.CPython Require Import ReferenceCode Retain ReferenceCounts BufferFillOwner
  CFunctionFrame CFunctionSwitch CFunctionClass CFunctionStorage CFunctionAlloc CFunctionNew
  CFunctionHeap CFunctionInstall.
From SnakeEyes.Examples.CFunctions Require Import Code.

Local Open Scope string_scope.

Section Ordinary.
  Context `{!refinedcG Σ} {W O Fn E : Type}.
  Variable m : function_model W O Fn E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver edge : loc -> O -> iProp Σ.
  Variable untracked tracked : W -> convention -> loc -> iProp Σ.
  Variable N : namespace.
  Variable address : Fn -> loc.
  Variable code : method_def Fn -> iProp Σ.

  (* A valid ordinary definition cannot reach either diagnostic helper
     or the non-null class retention path. *)
  Theorem wp_ordinary_physical_once e api a b c w :
    method_check b = Accepted c -> defining_class b = None ->
    fntbl_entry api (method_body e) -∗
    new_storage_once m runtime untracked e b c w -∗ track_storage runtime untracked tracked e -∗
    owner_clone runtime receiver edge (method_xnewref e) -∗
    method_entry N address code (arg_def a) (definition b) -∗
    method_inputs receiver a b -∗
    WP creation_call WithClass api (arg_def a,arg_self a,arg_module a,arg_class a)
      {{ constructor_result m runtime receiver edge tracked e a b w }}.
  Proof.
    iIntros (Hcheck Hcls) "Hapi Hnew #Htrack #Hclone #Hentry (Hself & Hmodule & Hcls)".
    destruct (class_required _ _ _ Hcheck) as [Hconv Hkind].
    have Hordinary : c ≠ DefiningClass.
    { intros Hc. apply Hkind in Hc as [x Hx]. congruence. }
    iEval (rewrite Hcls) in "Hcls". iDestruct "Hcls" as %Hnull.
    iApply (wp_method_frame _ _ _ e api a (definition b) _ with "Hapi Hentry").
    iIntros (frame Hl) "Hstack _ Hflags".
    iApply (wps_method_switch _ _ _ _ _ Hl with "Hstack Hflags"). iIntros "Hstack Hflags".
    rewrite /switch_label Hconv.
    iApply (wps_install_vector e frame a c _ with "Hstack"). iIntros "Hstack".
    iApply (wps_method_kind _ _ _ _ _ _ Hl Hconv with "Hstack Hflags"). iIntros "Hstack".
    iApply (wps_method_class _ _ _ _ _ Hl with "[] Hstack").
    { rewrite Hnull. iApply wp_if_precond_null. }
    iIntros "Hstack". rewrite (ordinary_case _ _ Hordinary) bool_decide_false; last by intros Hne; apply Hne.
    iApply (wps_allocate_function_once _ _ _ _ _ _ _ _ _ _ _ _ Hl Hcheck Hordinary Hcls
      with "Hnew Htrack Hclone Hstack [$Hself $Hmodule]"). by rewrite Hcls.
  Qed.

  Theorem wp_ordinary_physical e api a b c w :
    method_check b = Accepted c -> defining_class b = None ->
    fntbl_entry api (method_body e) -∗
    new_storage m runtime untracked e -∗ track_storage runtime untracked tracked e -∗
    owner_clone runtime receiver edge (method_xnewref e) -∗
    method_entry N address code (arg_def a) (definition b) -∗
    method_inputs receiver a b -∗ runtime w None -∗
    WP creation_call WithClass api (arg_def a,arg_self a,arg_module a,arg_class a)
      {{ constructor_result m runtime receiver edge tracked e a b w }}.
  Proof.
    iIntros (Hcheck Hcls) "Hapi #Hnew Htrack Hclone Hentry Hinputs Hw".
    iPoseProof ("Hnew" $! b c w with "[] Hw") as "Hcall"; first done.
    by iApply (wp_ordinary_physical_once _ _ _ _ _ _ Hcheck Hcls
      with "Hapi Hcall Htrack Hclone Hentry Hinputs").
  Qed.
End Ordinary.

Section Constructor.
  Context {Fn E : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_mapG Σ Id (builtin Id Fn)}.
  Local Notation W := (function_world Id Fn).
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable rest : option E -> iProp Σ.
  Variable ordinary method : Id.
  Variable header : loc -> iProp Σ.
  Variable untracked : W -> convention -> loc -> iProp Σ.
  Variable N : namespace.
  Variable address : Fn -> loc.
  Variable code : method_def Fn -> iProp Σ.
  Variable no_memory : W -> E -> W -> Prop.
  Variable invalid : method_def Fn -> invalid_method -> W -> E -> W -> Prop.
  Variable wrong : Id -> W -> E -> W -> Prop.
  Local Notation class_of := (@builtin_class Id Fn ordinary method).
  Local Notation record := (describe class_of).
  Local Notation model := (implementation class_of no_memory invalid wrong).
  Local Notation runtime := (function_runtime γ η ptr outside rest class_of).
  Local Notation tracked := (tracked_function ptr outside class_of header).
  Local Notation receiver := (counted_receiver γ ptr).
  Local Notation edge := (counted_owned γ ptr).
  Local Notation owned := (function_ownership γ η ptr class_of header N address code).

  Definition ordinary_entries e api : iProp Σ :=
    (fntbl_entry api (method_body e) ∗ ∃ xinc inc,
      fntbl_entry (method_xnewref e) (ReferenceCode.impl__Py_XNewRef xinc) ∗
      fntbl_entry xinc (ReferenceCode.impl_Py_XINCREF inc) ∗
      fntbl_entry inc ReferenceCode.impl_Py_INCREF)%I.

  Definition function_gc e : iProp Σ :=
    (new_storage model runtime untracked e ∗ track_storage runtime untracked (tracked e) e)%I.

  Definition construction e a b w v : iProp Σ :=
    (method_inputs receiver a b ∗
      ((⌜v = val_of_loc NULL_loc⌝ ∗ ∃ err after, ⌜no_memory w err after⌝ ∗ runtime after (Some err)) ∨
       (∃ x, ⌜v = val_of_loc (ptr x) ∧ table_heap w !! x = None ∧ record_valid (table_heap w) (record b)⌝ ∗
         owned e (ptr x) x ∗ runtime (install_row record w x b) None)))%I.

  Theorem wp_ordinary_client_once e client api a b c w :
    method_check b = Accepted c -> defining_class b = None ->
    fntbl_entry client (impl_client_method api) -∗ ordinary_entries e api -∗
    new_storage_once model runtime untracked e b c w -∗
    track_storage runtime untracked (tracked e) e -∗
    method_entry N address code (arg_def a) (definition b) -∗
    method_inputs receiver a b -∗
    WP creation_call WithClass client (arg_def a,arg_self a,arg_module a,arg_class a)
      {{ construction e a b w }}.
  Proof.
    iIntros (Hcheck Hcls) "Hclient [Hapi Hrefs] Hnew Htrack #Hentry Hinputs".
    iDestruct "Hrefs" as (xinc inc) "(Hx & Hxinc & Hinc)".
    iPoseProof (clone_counts runtime receiver edge with "Hx Hxinc Hinc []") as "Hclone";
      first iApply function_arguments.
    iPoseProof (wp_ordinary_physical_once model runtime receiver edge untracked (tracked e)
      N address code e api a b c w Hcheck Hcls with "Hapi Hnew Htrack Hclone Hentry Hinputs") as "Hcall".
    iApply (wp_forward [("def",PtrOp); ("self",PtrOp); ("module",PtrOp); ("cls",PtrOp)]
      client api [val_of_loc (arg_def a);val_of_loc (arg_self a);
                  val_of_loc (arg_module a);val_of_loc (arg_class a)] with "Hclient");
      [check_forwarder|check_arguments|].
    iApply wp_fupd. iApply (wp_wand with "Hcall"). iIntros (v) "[Hinputs [[-> Herr]|Hsuccess]]".
    - iDestruct "Herr" as (err after Hfail) "Hw". iModIntro. iFrame "Hinputs". iLeft.
      iSplit; first done. iExists err, after. iFrame. iPureIntro.
      rewrite /build_method /create -/(method_check b) Hcheck in Hfail. by apply Hfail.
    - iDestruct "Hsuccess" as (p c' [-> Hcheck']) "(Howned & Hgc & Hedges & Hw)".
      iPoseProof (function_publication γ η ptr outside rest class_of header N address code
        no_memory invalid wrong e) as "#Hpublish".
      iMod ("Hpublish" $! a b c' p w with "[] [] Hentry Hgc Howned Hedges Hw")
        as (x after Hcreated) "[Howned Hw]"; [done|by rewrite Hcls|].
      destruct Hcreated as [(Hfresh & Hvalid & ->) _].
      iAssert (⌜p = ptr x⌝)%I as %->; first by iDestruct "Howned" as "[[$ _] _]".
      iModIntro. iFrame "Hinputs". iRight. iExists x. by iFrame.
  Qed.

  Theorem wp_ordinary_client e client api a b c w :
    method_check b = Accepted c -> defining_class b = None ->
    fntbl_entry client (impl_client_method api) -∗ ordinary_entries e api -∗ function_gc e -∗
    method_entry N address code (arg_def a) (definition b) -∗
    method_inputs receiver a b -∗ runtime w None -∗
    WP creation_call WithClass client (arg_def a,arg_self a,arg_module a,arg_class a)
      {{ construction e a b w }}.
  Proof.
    iIntros (Hcheck Hcls) "Hclient Hentries [#Hnew Htrack] Hentry Hinputs Hw".
    iPoseProof ("Hnew" $! b c w with "[] Hw") as "Hcall"; first done.
    by iApply (wp_ordinary_client_once _ _ _ _ _ _ _ Hcheck Hcls
      with "Hclient Hentries Hcall Htrack Hentry Hinputs").
  Qed.
End Constructor.
