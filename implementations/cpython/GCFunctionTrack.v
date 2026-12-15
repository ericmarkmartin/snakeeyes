From iris.base_logic.lib Require Import ghost_map invariants.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects ObjectTable MethodDef CFunctions FunctionStorage.
From SnakeEyes.Iris Require Import Ownership CFunctions.
From SnakeEyes.CAPI Require Import Reference MethodDef CFunctions.
From SnakeEyes.CPython Require Import CountWord ReferenceCounts CFunctionFrame CFunctionStorage
  CFunctionCheck CFunctionClients CFunctionHeap CFunctionInstall CFunctionOrdinary CFunctionEcho
  CFunctionRoundtrip GCNewFrame GCFunction GCTrackFrame GCTrack.
From SnakeEyes.Examples.CFunctions Require Import Code.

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
  Variable extra : loc -> iProp Σ.
  Variable no_memory : W -> E -> W -> Prop.
  Variable invalid : method_def Fn -> invalid_method -> W -> E -> W -> Prop.
  Variable wrong : Id -> W -> E -> W -> Prop.
  Variable collector : track_env.
  Variable t interp head : loc.
  Local Notation class_of := (@builtin_class Id Fn ordinary method).
  Local Notation model := (implementation class_of no_memory invalid wrong).

  Definition gc_rest err : iProp Σ :=
    (track_context collector t interp head ∗
     (∃ objects, gc_generation head objects) ∗ rest err)%I.

  Definition function_header p : iProp Σ := (upper_half p ∗ extra p)%I.

  Definition fresh_payload e (w : W) c p : iProp Σ :=
    let cls := if c is DefiningClass then method else ordinary in
    (gc_fresh p ∗ extra p ∗ ∃ x, ⌜p = ptr x ∧ table_heap w !! x = None ∧ outside x = 0%nat ∧
      ptr cls = allocation_type e c ∧ is_class (table_heap w) cls⌝)%I.

  Local Notation runtime := (function_runtime γ η ptr outside gc_rest class_of).
  Local Notation tracked := (tracked_function ptr outside class_of function_header).
  Definition untracked e := before_tracking (fresh_payload e) e.

  Lemma function_gc_track e :
    track_entries collector (gc_track e) -∗
    track_storage runtime (untracked e) (tracked e) e.
  Proof.
    iIntros "#Htrack !>" (w c p) "(Hcount & Hhigh & Hsat & Hfresh & Hextra & Hidentity) Hw".
    iDestruct "Hidentity" as (x) "%Hid".
    destruct Hid as (-> & Hfresh & Houtside & Hptr & Hclass).
    iDestruct "Hw" as (roots) "(Htable & Hcounts & Hctx & Hlist & Hrest)".
    iDestruct "Hlist" as (objects) "Hlist".
    iPoseProof (wp_track_append with "Htrack Hctx Hlist Hfresh") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[Hctx Hlist]".
    iSplitL "Hcount Hhigh Hsat Hextra".
    - iEval (rewrite -Hptr) in "Hsat".
      iApply (tracked_builtin ptr outside ordinary method function_header e w c x
        Hfresh Houtside Hptr Hclass with "Hcount Hsat [$Hhigh $Hextra]").
    - iExists roots. iFrame "Htable Hcounts Hctx Hrest". by iExists (objects ++ [ptr x]).
  Qed.

  Theorem function_gc_link e g :
    gc_new_entries g (gc_new e) -∗ track_entries collector (gc_track e) -∗
    function_allocator model runtime (fresh_payload e) e g -∗
    function_gc γ η ptr outside gc_rest ordinary method function_header
      (untracked e) no_memory invalid wrong e.
  Proof.
    iIntros "Hnew Htrack Halloc". iSplitL "Hnew Halloc".
    - by iApply (function_gc_new with "Hnew Halloc").
    - by iApply (function_gc_track with "Htrack").
  Qed.

  Variable N : namespace.
  Variable address : Fn -> loc.
  Variable retain : loc.
  Local Notation receiver := (counted_receiver γ ptr).

  (* The creation and invocation clients now use the generated allocation,
     type initialization, reference and GC registration code. *)
  Theorem wp_create_echo_gc e g f ctor api direct dp h m d q self module p y w :
    convention_of (method_flags d) = Some OneArg ->
    ordinary_type e = getter_base (function_env f) ->
    fntbl_entry ctor (impl_client_method api) -∗ ordinary_entries e api -∗
    gc_new_entries g (gc_new e) -∗ track_entries collector (gc_track e) -∗
    function_allocator model runtime (fresh_payload e) e g -∗
    echo_entries retain f direct -∗
    fntbl_entry (address (method_code d)) (impl_client_echo retain) -∗
    method_fields address dp d q -∗ live_argument receiver h self -∗
    live_argument receiver m module -∗ reference receiver p y -∗ runtime w None -∗
    WP creation_call WithClass ctor (dp,h,m,NULL_loc)
      {{ echo_roundtrip γ η ptr outside gc_rest ordinary method function_header N address retain
          no_memory e f direct (MethodArgs dp h m NULL_loc) (Builtin d self module None) p y w }}.
  Proof.
    iIntros (Hkind Hbase)
      "Hctor Hentries Hnew Htrack Halloc Hdirect Hecho Hfields Hself Hmodule Hy Hw".
    iPoseProof (function_gc_link with "Hnew Htrack Halloc") as "Hgc".
    by iApply (wp_create_echo γ η ptr outside gc_rest ordinary method function_header
      (untracked e) N address retain no_memory invalid wrong e f ctor api direct dp h m d q
      self module p y w Hkind Hbase with
      "Hctor Hentries Hgc Hdirect Hecho Hfields Hself Hmodule Hy Hw").
  Qed.
End Constructor.
