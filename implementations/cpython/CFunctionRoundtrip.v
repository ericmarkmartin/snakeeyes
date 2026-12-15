From iris.base_logic.lib Require Import ghost_map invariants.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects ObjectTable MethodDef CFunctions FunctionStorage.
From SnakeEyes.Iris Require Import Ownership CFunctions.
From SnakeEyes.CAPI Require Import Reference MethodDef CFunctions.
From SnakeEyes.CPython Require Import ReferenceCounts CFunctionFrame CFunctionStorage CFunctionCheck
  CFunctionClients CFunctionHeap CFunctionInstall CFunctionOrdinary CFunctionEcho.
From SnakeEyes.Examples.CFunctions Require Import Code.

Section Roundtrip.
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
  Variable retain : loc.
  Variable no_memory : W -> E -> W -> Prop.
  Variable invalid : method_def Fn -> invalid_method -> W -> E -> W -> Prop.
  Variable wrong : Id -> W -> E -> W -> Prop.
  Local Notation class_of := (@builtin_class Id Fn ordinary method).
  Local Notation record := (describe class_of).
  Local Notation runtime := (function_runtime γ η ptr outside rest class_of).
  Local Notation receiver := (counted_receiver γ ptr).
  Local Notation ref := (reference receiver).
  Local Notation registered := (echo_code address retain).
  Local Notation gc := (function_gc γ η ptr outside rest ordinary method header
    untracked no_memory invalid wrong).
  Local Notation result := (echo_result γ η ptr outside rest ordinary method header N address retain).

  (* The second call receives the first call's exact return value. Its
     proof needs no additional view, liveness evidence or code premise. *)
  Definition echo_roundtrip e f (direct : loc) a b (p : loc) y w (v : val) : iProp Σ :=
    (method_entry N address registered (arg_def a) (definition b) ∗ method_inputs receiver a b ∗
     ((⌜v = val_of_loc NULL_loc⌝ ∗ ref p y ∗ ∃ err after,
         ⌜no_memory w err after⌝ ∗ runtime after (Some err)) ∨
      (∃ x, ⌜v = val_of_loc (ptr x) ∧ table_heap w !! x = None ∧ record_valid (table_heap w) (record b)⌝ ∗
        WP Call (Val direct) [Val v;Val p]
          {{ result e f (ptr x) x b p y (install_row record w x b) }})))%I.

  Theorem wp_create_echo_once e f ctor api direct dp h m d q self module p y w :
    convention_of (method_flags d) = Some OneArg ->
    ordinary_type e = getter_base (function_env f) ->
    fntbl_entry ctor (impl_client_method api) -∗ ordinary_entries e api -∗
    new_storage_once (implementation class_of no_memory invalid wrong) runtime untracked e
      (Builtin d self module None) OneArg w -∗
    track_storage runtime untracked (tracked_function ptr outside class_of header e) e -∗
    echo_entries retain f direct -∗
    fntbl_entry (address (method_code d)) (impl_client_echo retain) -∗
    method_fields address dp d q -∗ live_argument receiver h self -∗
    live_argument receiver m module -∗ ref p y -∗
    WP creation_call WithClass ctor (dp,h,m,NULL_loc)
      {{ echo_roundtrip e f direct (MethodArgs dp h m NULL_loc)
          (Builtin d self module None) p y w }}.
  Proof.
    iIntros (Hkind Hbase) "Hctor Hentries Hnew Htrack Hdirect #Hecho Hfields Hself Hmodule Hy".
    set a := MethodArgs dp h m NULL_loc. set b := Builtin d self module None.
    have Hcheck : method_check b = Accepted OneArg by rewrite /method_check /check_method /b /= Hkind.
    iMod (publish_method N address registered dp d q with "Hfields []") as "#Hentry"; first by iModIntro.
    iPoseProof (wp_ordinary_client_once γ η ptr outside rest ordinary method header untracked N address
      registered no_memory invalid wrong e ctor api a b OneArg w Hcheck eq_refl
      with "Hctor Hentries Hnew Htrack Hentry [$Hself $Hmodule]") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (v) "[Hinputs [Herr|Hsuccess]]".
    - iFrame "Hentry Hinputs". iLeft. iFrame "Hy". done.
    - iDestruct "Hsuccess" as (x [-> [Hfresh Hvalid]]) "[Howned Hw]".
      iFrame "Hentry Hinputs". iRight. iExists x. iSplit; first done.
      have Hrow : rows (install_row record w x b) !! x = Some b by simpl; rewrite lookup_insert_eq.
      by iApply (wp_owned_echo γ η ptr outside rest ordinary method header N address retain
        e f direct (ptr x) x b p y _ Hrow Hkind Hbase with "Hdirect Howned Hy Hw").
  Qed.

  Theorem wp_create_echo e f ctor api direct dp h m d q self module p y w :
    convention_of (method_flags d) = Some OneArg ->
    ordinary_type e = getter_base (function_env f) ->
    fntbl_entry ctor (impl_client_method api) -∗ ordinary_entries e api -∗ gc e -∗
    echo_entries retain f direct -∗
    fntbl_entry (address (method_code d)) (impl_client_echo retain) -∗
    method_fields address dp d q -∗ live_argument receiver h self -∗
    live_argument receiver m module -∗ ref p y -∗ runtime w None -∗
    WP creation_call WithClass ctor (dp,h,m,NULL_loc)
      {{ echo_roundtrip e f direct (MethodArgs dp h m NULL_loc)
          (Builtin d self module None) p y w }}.
  Proof.
    iIntros (Hkind Hbase) "Hctor Hentries [#Hnew Htrack] Hdirect Hecho Hfields Hself Hmodule Hy Hw".
    iPoseProof ("Hnew" $! (Builtin d self module None) OneArg w with "[] Hw") as "Hcall".
    { iPureIntro. by rewrite /method_check /check_method /= Hkind. }
    by iApply (wp_create_echo_once e f ctor api direct dp h m d q self module p y w Hkind Hbase
      with "Hctor Hentries Hcall Htrack Hdirect Hecho Hfields Hself Hmodule Hy").
  Qed.
End Roundtrip.
