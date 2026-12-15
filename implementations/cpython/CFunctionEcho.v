From iris.base_logic.lib Require Import ghost_map invariants.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects ObjectTable MethodDef CFunctions FunctionStorage.
From SnakeEyes.Iris Require Import Ownership CFunctions.
From SnakeEyes.CAPI Require Import Unary Binary Reference MethodDef CFunctions Forward.
From SnakeEyes.CPython Require Import ReferenceCode Retain ReferenceCounts CFunctionFrame
  CFunctionView CFunctionCheck CFunctionClients CFunctionHeap CFunctionInstall CFunctionOpen.
From SnakeEyes.Examples.CFunctions Require Import Code Proof.

Section Echo.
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
  Variable N : namespace.
  Variable address : Fn -> loc.
  Variable retain : loc.
  Local Notation class_of := (@builtin_class Id Fn ordinary method).
  Local Notation runtime := (function_runtime γ η ptr outside rest class_of).
  Local Notation receiver := (counted_receiver γ ptr).
  Local Notation edge := (counted_owned γ ptr).
  Local Notation ref := (reference receiver).
  Local Notation registered := (echo_code address retain).
  Local Notation owned := (function_ownership γ η ptr class_of header N address registered).
  Local Notation remaining := (function_remainder γ η ptr class_of header).
  Local Notation resolve := (λ _ : W, ptr).
  Local Notation resident := (λ w : W, live (table_heap w)).
  Local Notation view := (inspected N address registered resident resolve).

  Definition echo_entries f client : iProp Σ :=
    (direct_code f client ∗ ∃ xinc inc,
      fntbl_entry retain (ReferenceCode.impl_Py_IncRef xinc) ∗
      fntbl_entry xinc (ReferenceCode.impl_Py_XINCREF inc) ∗
      fntbl_entry inc ReferenceCode.impl_Py_INCREF)%I.

  Definition echo_result e f h x b p y w v : iProp Σ :=
    (⌜v = val_of_loc (ptr y)⌝ ∗ remaining e h x b ∗ view (function_env f) h w (Some b) ∗
      ref p y ∗ root γ y ∗ runtime w None)%I.

  (* A freshly constructed object contains the type, method, receiver and
     code evidence needed to call through the two exported getters. *)
  Theorem wp_owned_echo e f client h x b p y w :
    rows w !! x = Some b -> convention_of (flags b) = Some OneArg ->
    ordinary_type e = getter_base (function_env f) ->
    echo_entries f client -∗ owned e h x -∗ ref p y -∗ runtime w None -∗
    WP call_pair client h p {{ echo_result e f h x b p y w }}.
  Proof.
    iIntros (Hrow Hkind Hbase) "[Hcode Hrefs] Howned Hy Hw".
    iDestruct "Hrefs" as (xinc inc) "(Hretain & Hxinc & Hinc)".
    have Hordinary : convention_of (flags b) ≠ Some DefiningClass by congruence.
    iDestruct (open_ordinary_function _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrow Hordinary Hbase
      with "Howned Hw") as "(Hkeep & Hview & Hw)".
    iAssert (registered (definition b)) as "#Hecho".
    { iDestruct "Hview" as "[_ Hfields]".
      iDestruct "Hfields" as (ml) "(_ & [_ #Hecho] & _)". done. }
    iPoseProof (wp_Py_IncRef runtime receiver edge with "Hretain Hxinc Hinc []")
      as "Hinc"; first iApply function_arguments.
    iPoseProof (wp_echo runtime receiver edge resident resolve with "Hecho Hinc") as "Hcb".
    iPoseProof (wp_known_direct runtime receiver edge N address registered resident resolve
      f client h p y w b (λ _ z, succeed z) Hkind with "Hcode Hview Hcb Hy Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "(Hview & Hy & Hpost)".
    iDestruct "Hpost" as (out after [-> ->]) "[Howned Hw]".
    iDestruct "Howned" as (q [Hv Hnz]) "[-> Hr]". iFrame.
    iPureIntro. destruct (val_of_to_loc _ _ Hv) as [Heq|[_ Heq]]; first done.
    by rewrite Heq in Hnz.
  Qed.
End Echo.
