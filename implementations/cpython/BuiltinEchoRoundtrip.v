From iris.base_logic.lib Require Import ghost_map invariants.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects ObjectTable MethodDef CFunctions FunctionStorage.
From SnakeEyes.Iris Require Import Ownership CFunctions.
From SnakeEyes.CAPI Require Import Reference MethodDef CFunctions.
From SnakeEyes.CPython Require Import ReferenceCounts CFunctionFrame CFunctionStorage CFunctionCheck
  CFunctionClients CFunctionHeap CFunctionInstall CFunctionOrdinary VectorFields VectorBuiltin
  BuiltinVectorFrame BuiltinEcho.
From SnakeEyes.Examples.CFunctions Require Import Code.

Section Roundtrip.
  Context {Fn E : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_mapG Σ Id (builtin Id Fn)}.
  Local Notation W := (function_world Id Fn).
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable rest inner : option E -> iProp Σ.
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
  Variable check : effect W unit E.
  Variable entered : iProp Σ.
  Variable vector : vector_symbols.
  Variable builtin_env : builtin_vector_symbols.
  Variable t : loc.

  Local Notation source := (echo_source γ η ptr outside rest inner ordinary method
    retain check entered vector builtin_env t).
  Local Notation client_support := (echo_client_entries γ η ptr outside rest inner ordinary method
    retain check entered vector builtin_env t).
  Local Notation support := (echo_vector_entries γ η ptr outside rest inner ordinary method
    retain check entered vector builtin_env t).
  Local Notation result := (echo_vector_result γ η ptr outside rest ordinary method
    header N address retain check).

  (* On success the continuation calls the selected one-argument entry on
     the exact returned pointer. If allocation fails the class loan and
     the argument are returned without invoking the callback. *)
  Definition vector_roundtrip e getters bits (call : loc) a b (p : loc) y w (v : val) : iProp Σ :=
    (method_entry N address registered (arg_def a) (definition b) ∗ method_inputs receiver a b ∗
     ((⌜v = val_of_loc NULL_loc⌝ ∗ builtin_vector_class e OneArg bits ∗ ref p y ∗
       ∃ err after, ⌜no_memory w err after⌝ ∗ runtime after (Some err)) ∨
      (∃ x, ⌜v = val_of_loc (ptr x) ∧ table_heap w !! x = None ∧ record_valid (table_heap w) (record b)⌝ ∗
        WP Call (Val call) [Val v; Val p]
          {{ result e getters bits (ptr x) x b p y (install_row record w x b) }})))%I.

  Theorem wp_create_single_echo_once offset e getters bits ctor api call slot fn dp h m d q self module p y w :
    convention_of (method_flags d) = Some OneArg ->
    ordinary_type e = getter_base getters -> one_argument e = fn_loc slot ->
    address (method_code d) = fn_loc fn ->
    (forall before mid, check before (Returned tt) mid -> mid = before) ->
    fntbl_entry ctor (impl_client_method api) -∗ ordinary_entries e api -∗
    new_storage_once (implementation class_of no_memory invalid wrong) runtime untracked e
      (Builtin d self module None) OneArg w -∗
    track_storage runtime untracked (tracked_function ptr outside class_of header e) e -∗
    source offset call slot -∗ builtin_vector_class e OneArg bits -∗
    fntbl_entry (address (method_code d)) (impl_client_echo retain) -∗
    method_fields address dp d q -∗ live_argument receiver h self -∗
    live_argument receiver m module -∗ ref p y -∗
    WP creation_call WithClass ctor (dp,h,m,NULL_loc)
      {{ vector_roundtrip e getters bits call (MethodArgs dp h m NULL_loc)
          (Builtin d self module None) p y w }}.
  Proof.
    iIntros (Hkind Hbase Hslot Hfn Hsame)
      "Hctor Hentries Hnew Htrack Hcall Hclass #Hecho Hfields Hself Hmodule Hy".
    set a := MethodArgs dp h m NULL_loc. set b := Builtin d self module None.
    have Hcheck : method_check b = Accepted OneArg by rewrite /method_check /check_method /b /= Hkind.
    iMod (publish_method N address registered dp d q with "Hfields []") as "#Hentry"; first by iModIntro.
    iPoseProof (wp_ordinary_client_once γ η ptr outside rest ordinary method header untracked N address
      registered no_memory invalid wrong e ctor api a b OneArg w Hcheck eq_refl
      with "Hctor Hentries Hnew Htrack Hentry [$Hself $Hmodule]") as "Hcreate"; first done.
    iApply (wp_wand with "Hcreate"). iIntros (v) "[Hinputs [Herr|Hsuccess]]".
    - iFrame "Hentry Hinputs". iLeft. iFrame "Hclass Hy". done.
    - iDestruct "Hsuccess" as (x [-> [Hfresh Hvalid]]) "[Howned Hw]".
      iFrame "Hentry Hinputs". iRight. iExists x. iSplit; first done.
      have Hrow : rows (install_row record w x b) !! x = Some b by simpl; rewrite lookup_insert_eq.
      by iApply (wp_owned_single_echo γ η ptr outside rest inner ordinary method header N address retain
        check entered vector builtin_env t offset e getters call slot fn bits (ptr x) x b p y _
        Hrow Hkind Hbase Hslot Hfn (Hsame _) with "Hcall Hclass Howned Hy Hw").
  Qed.

  Theorem wp_create_single_echo offset e getters bits ctor api call slot fn dp h m d q self module p y w :
    convention_of (method_flags d) = Some OneArg ->
    ordinary_type e = getter_base getters -> one_argument e = fn_loc slot ->
    address (method_code d) = fn_loc fn ->
    (forall before mid, check before (Returned tt) mid -> mid = before) ->
    fntbl_entry ctor (impl_client_method api) -∗ ordinary_entries e api -∗ gc e -∗
    source offset call slot -∗ builtin_vector_class e OneArg bits -∗
    fntbl_entry (address (method_code d)) (impl_client_echo retain) -∗
    method_fields address dp d q -∗ live_argument receiver h self -∗
    live_argument receiver m module -∗ ref p y -∗ runtime w None -∗
    WP creation_call WithClass ctor (dp,h,m,NULL_loc)
      {{ vector_roundtrip e getters bits call (MethodArgs dp h m NULL_loc)
          (Builtin d self module None) p y w }}.
  Proof.
    iIntros (Hkind Hbase Hslot Hfn Hsame)
      "Hctor Hentries [#Hnew Htrack] Hcall Hclass Hecho Hfields Hself Hmodule Hy Hw".
    iPoseProof ("Hnew" $! (Builtin d self module None) OneArg w with "[] Hw") as "Hnew'".
    { iPureIntro. by rewrite /method_check /check_method /= Hkind. }
    by iApply (wp_create_single_echo_once offset e getters bits ctor api call slot fn dp h m d q self
      module p y w Hkind Hbase Hslot Hfn Hsame with
      "Hctor Hentries Hnew' Htrack Hcall Hclass Hecho Hfields Hself Hmodule Hy").
  Qed.

  Theorem wp_create_vector_echo_once e getters bits ctor api call slot fn dp h m d q self module p y w :
    convention_of (method_flags d) = Some OneArg ->
    ordinary_type e = getter_base getters -> one_argument e = fn_loc slot ->
    address (method_code d) = fn_loc fn ->
    (forall before mid, check before (Returned tt) mid -> mid = before) ->
    fntbl_entry ctor (impl_client_method api) -∗ ordinary_entries e api -∗
    new_storage_once (implementation class_of no_memory invalid wrong) runtime untracked e
      (Builtin d self module None) OneArg w -∗
    track_storage runtime untracked (tracked_function ptr outside class_of header e) e -∗
    support call slot -∗ builtin_vector_class e OneArg bits -∗
    fntbl_entry (address (method_code d)) (impl_client_echo retain) -∗
    method_fields address dp d q -∗ live_argument receiver h self -∗
    live_argument receiver m module -∗ ref p y -∗
    WP creation_call WithClass ctor (dp,h,m,NULL_loc)
      {{ vector_roundtrip e getters bits call (MethodArgs dp h m NULL_loc)
          (Builtin d self module None) p y w }}.
  Proof.
    iIntros (Hkind Hbase Hslot Hfn Hsame) "Hctor Hentries Hnew Htrack Hcall".
    iPoseProof (native_echo_source with "Hcall") as "Hsource".
    by iApply (wp_create_single_echo_once true e getters bits ctor api call slot fn dp h m d q
      self module p y w Hkind Hbase Hslot Hfn Hsame with
      "Hctor Hentries Hnew Htrack Hsource").
  Qed.

  Theorem wp_create_vector_echo e getters bits ctor api call slot fn dp h m d q self module p y w :
    convention_of (method_flags d) = Some OneArg ->
    ordinary_type e = getter_base getters -> one_argument e = fn_loc slot ->
    address (method_code d) = fn_loc fn ->
    (forall before mid, check before (Returned tt) mid -> mid = before) ->
    fntbl_entry ctor (impl_client_method api) -∗ ordinary_entries e api -∗ gc e -∗
    support call slot -∗ builtin_vector_class e OneArg bits -∗
    fntbl_entry (address (method_code d)) (impl_client_echo retain) -∗
    method_fields address dp d q -∗ live_argument receiver h self -∗
    live_argument receiver m module -∗ ref p y -∗ runtime w None -∗
    WP creation_call WithClass ctor (dp,h,m,NULL_loc)
      {{ vector_roundtrip e getters bits call (MethodArgs dp h m NULL_loc)
          (Builtin d self module None) p y w }}.
  Proof.
    iIntros (Hkind Hbase Hslot Hfn Hsame) "Hctor Hentries Hgc Hcall".
    iPoseProof (native_echo_source with "Hcall") as "Hsource".
    by iApply (wp_create_single_echo true e getters bits ctor api call slot fn dp h m d q
      self module p y w Hkind Hbase Hslot Hfn Hsame with
      "Hctor Hentries Hgc Hsource").
  Qed.

  Theorem wp_create_client_echo_once e getters bits ctor api call vector_api slot fn dp h m d q self module p y w :
    convention_of (method_flags d) = Some OneArg ->
    ordinary_type e = getter_base getters -> one_argument e = fn_loc slot ->
    address (method_code d) = fn_loc fn ->
    (forall before mid, check before (Returned tt) mid -> mid = before) ->
    fntbl_entry ctor (impl_client_method api) -∗ ordinary_entries e api -∗
    new_storage_once (implementation class_of no_memory invalid wrong) runtime untracked e
      (Builtin d self module None) OneArg w -∗
    track_storage runtime untracked (tracked_function ptr outside class_of header e) e -∗
    client_support call vector_api slot -∗ builtin_vector_class e OneArg bits -∗
    fntbl_entry (address (method_code d)) (impl_client_echo retain) -∗
    method_fields address dp d q -∗ live_argument receiver h self -∗
    live_argument receiver m module -∗ ref p y -∗
    WP creation_call WithClass ctor (dp,h,m,NULL_loc)
      {{ vector_roundtrip e getters bits call (MethodArgs dp h m NULL_loc)
          (Builtin d self module None) p y w }}.
  Proof.
    iIntros (Hkind Hbase Hslot Hfn Hsame) "Hctor Hentries Hnew Htrack Hcall".
    iPoseProof (client_echo_source with "Hcall") as "Hsource".
    by iApply (wp_create_single_echo_once false e getters bits ctor api call slot fn dp h m d q
      self module p y w Hkind Hbase Hslot Hfn Hsame with
      "Hctor Hentries Hnew Htrack Hsource").
  Qed.

  Theorem wp_create_client_echo e getters bits ctor api call vector_api slot fn dp h m d q self module p y w :
    convention_of (method_flags d) = Some OneArg ->
    ordinary_type e = getter_base getters -> one_argument e = fn_loc slot ->
    address (method_code d) = fn_loc fn ->
    (forall before mid, check before (Returned tt) mid -> mid = before) ->
    fntbl_entry ctor (impl_client_method api) -∗ ordinary_entries e api -∗ gc e -∗
    client_support call vector_api slot -∗ builtin_vector_class e OneArg bits -∗
    fntbl_entry (address (method_code d)) (impl_client_echo retain) -∗
    method_fields address dp d q -∗ live_argument receiver h self -∗
    live_argument receiver m module -∗ ref p y -∗ runtime w None -∗
    WP creation_call WithClass ctor (dp,h,m,NULL_loc)
      {{ vector_roundtrip e getters bits call (MethodArgs dp h m NULL_loc)
          (Builtin d self module None) p y w }}.
  Proof.
    iIntros (Hkind Hbase Hslot Hfn Hsame) "Hctor Hentries Hgc Hcall".
    iPoseProof (client_echo_source with "Hcall") as "Hsource".
    by iApply (wp_create_single_echo false e getters bits ctor api call slot fn dp h m d q
      self module p y w Hkind Hbase Hslot Hfn Hsame with
      "Hctor Hentries Hgc Hsource").
  Qed.
End Roundtrip.
