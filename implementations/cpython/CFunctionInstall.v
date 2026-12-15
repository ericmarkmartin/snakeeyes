From iris.base_logic.lib Require Import ghost_map invariants.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects ObjectTable MethodDef CFunctions FunctionStorage.
From SnakeEyes.Iris Require Import Ownership CFunctions.
From SnakeEyes.CAPI Require Import CFunctions.
From SnakeEyes.CPython Require Import Increment ReferenceCode ReferenceCounts CFunctionNewCode
  CFunctionFrame CFunctionStorage CFunctionError CFunctionNewClients CFunctionHeap.
From SnakeEyes.Examples.CFunctions Require Import Code.

(* For a validated definition, the optional class determines the
   CPython object layout. The two type objects are static. *)
Definition builtin_class {Id Fn} (ordinary method : Id) (b : builtin Id Fn) :=
  if defining_class b is Some _ then method else ordinary.

Lemma builtin_class_checked {Id Fn} ordinary method (b : builtin Id Fn) c :
  method_check b = Accepted c ->
  builtin_class ordinary method b = if c is DefiningClass then method else ordinary.
Proof.
  rewrite /method_check /check_method /builtin_class.
  destruct (convention_of _) as [[]|], (defining_class b); try discriminate; by intros [= <-].
Qed.

Section Install.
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
  Local Notation model := (implementation class_of no_memory invalid wrong).
  Local Notation runtime := (function_runtime γ η ptr outside rest class_of).
  Local Notation tracked := (tracked_function ptr outside class_of header).
  Local Notation receiver := (counted_receiver γ ptr).
  Local Notation edge := (counted_owned γ ptr).
  Local Notation owned := (function_ownership γ η ptr class_of header N address code).

  Lemma tracked_builtin e (w : W) c x :
    let t := if c is DefiningClass then method else ordinary in
    table_heap w !! x = None -> outside x = 0%nat ->
    ptr t = allocation_type e c -> is_class (table_heap w) t ->
    low_count (ptr x) 1 -∗ low_count (ptr t) (max_int u32) -∗
    header (ptr x) -∗ tracked e w c (ptr x).
  Proof.
    iIntros (t Hfresh Houtside Hptr Hclass) "Hx Ht Hheader".
    iExists x, t. iFrame. iPureIntro. repeat split; try done.
    intros b Hcheck. by apply builtin_class_checked.
  Qed.

  Definition constructor_services e : iProp Σ :=
    (new_storage model runtime untracked e ∗ track_storage runtime untracked (tracked e) e ∗
     flags_error model runtime e ∗ class_error model runtime e)%I.

  Definition constructor_entries e api : iProp Σ :=
    (fntbl_entry api (method_body e) ∗
     ∃ xinc inc, fntbl_entry (method_xnewref e) (ReferenceCode.impl__Py_XNewRef xinc) ∗
       fntbl_entry (method_newref e) (ReferenceCode.impl__Py_NewRef inc) ∗
       fntbl_entry xinc (ReferenceCode.impl_Py_XINCREF inc) ∗ fntbl_entry inc ReferenceCode.impl_Py_INCREF)%I.

  Lemma counted_constructor_link e api :
    constructor_entries e api -∗ constructor_services e -∗
    constructor_link model runtime receiver edge (owned e) untracked (tracked e) N address code e api.
  Proof.
    iIntros "[Hapi Hrefs] (Hnew & Htrack & Hflags & Hclass)".
    iFrame "Hapi Hrefs Hnew Htrack Hflags Hclass".
    iSplit; [iApply function_arguments|iApply function_publication].
  Qed.

  Theorem wp_counted_method e api :
    constructor_entries e api -∗ constructor_services e -∗
    create_api model runtime receiver (owned e) N address code WithClass api.
  Proof.
    iIntros "Hentries Hservices".
    iPoseProof (counted_constructor_link with "Hentries Hservices") as "Hlink".
    by iApply (wp_constructor with "Hlink").
  Qed.

  Theorem wp_counted_new e client basic extended api :
    fntbl_entry client (impl_client_new basic) -∗
    fntbl_entry basic (impl_PyCFunction_New extended) -∗
    fntbl_entry extended (impl_PyCFunction_NewEx api) -∗
    constructor_entries e api -∗ constructor_services e -∗
    create_api model runtime receiver (owned e) N address code Basic client.
  Proof.
    iIntros "Hclient Hbasic Hextended Hentries Hservices".
    iPoseProof (counted_constructor_link with "Hentries Hservices") as "Hlink".
    by iApply (wp_new_client with
      "Hclient Hbasic Hextended Hlink").
  Qed.
End Install.
