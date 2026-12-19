From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CacheProgram RootDrain TupleRelease.
From SnakeEyes.Iris Require Import Ownership Collection CountedGraph RootList.
From SnakeEyes.CAPI Require Import Unary PointerArray.
From SnakeEyes.CPython Require Import ReferenceWrappers DropContinuation ReleaseCode Increment
  SizeDispatch Payload GCReference GCLinks GCTrackFrame GCTrack ObjectDropType ObjectDrop
  TupleArrayFrame TuplePushFrame TupleFreeCode TupleFreeFrame TupleDropCache TupleDropQueue
  ExactRoots ExactLast TupleDetach.
Require SnakeEyes.CPython.ObjectDropCode.

Local Open Scope Z_scope.

Section Drop.
  Context `{!refinedcG Σ}.

  Definition tuple_release_entries e push api dealloc :=
    (fntbl_entry api (impl_Py_DecRef (td_xdec e)) ∗
      xdecref_entries (td_xdec e) dealloc ∗
      fntbl_entry dealloc (ObjectDropCode.impl__Py_Dealloc (td_runtime e) (td_type e)) ∗
      fntbl_entry (td_type e) ObjectDropCode.impl_Py_TYPE ∗ small_drop_entries e push)%I.

  Definition releasing_tuple e push p xs :=
    (loc_in_bounds p (ly_size struct_tupleobject) ∗
      object_type p (push_base push) ∗
      destructor_slot (push_base push) (td_self e) ∗
      var_size p (length xs) ∗ pointer_array (tuple_start p) 1 xs)%I.

  Context {W : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable outside : Id -> nat.
  Variable fixed : Id -> bool.
  Variable ptr : Id -> loc.
  Local Notation current := (exact_state (W:=W) γ η outside fixed ptr).

  (* Run the release and destructor through cache insertion. Element
     callbacks see the updated graph, thread budget and unlinked GC
     chain. A separate read share pins the static tuple type at max. *)
  Theorem wp_exact_tuple_release e push api dealloc t interp b succ pred h w rs err x d xs
      (P : Z -> loc -> iProp Σ) :
    let p := ptr x in let n := Z.of_nat (length xs) in
    1 ≤ n ≤ 20 -> 50 < b -> plain h x d xs ->
    fixed (class_id d) = true -> push_base push = ptr (class_id d) ->
    exact_last outside fixed h (with_indicator rs err) x ->
    tuple_release_entries e push api dealloc -∗ releasing_tuple e push p (ptr <$> xs) -∗
    tuple_threads push t interp b -∗ tracer_disabled (td_runtime e) -∗
    low_count (push_base push) (max_int u32) -∗ insertion Pointer succ pred p -∗
    root γ x -∗ current h w (register rs (Some x)) err -∗
    (retired γ x -∗ list_roots γ (rev xs) -∗
      current (<[x := None]> h) w (pinned rs (rev xs)) err -∗
      tuple_threads push t interp (b-1) -∗ gc_tail succ pred -∗
      tracer_disabled (td_runtime e) -∗ destructor_slot (push_base push) (td_self e) -∗
      drop_queue ptr (td_xdec e) (rev xs) (cache_ready push t interp (b-1) n P)) -∗
    WP call_ptr api p {{ _, low_count (push_base push) (max_int u32) ∗
      cache_exit push t interp b p n P }}.
  Proof.
    iIntros (p n Hn Hb Hplain Hfixed Hbase Hlast)
      "(Hapi & Hxdec & Hdealloc & Htype & Htuple) (#Hp & Hword & Hslot & Hsize & Hxs)
        Hthreads Htrace Hcls Hgc Hx Hw Hitems".
    iApply (wp_reference_void _ _ _ _ _ (val_to_of_loc _) with "Hapi").
    iApply (wp_exact_last outside fixed γ η ptr _ _ _ _ _ _ _ _ Hlast with "Hxdec Hx Hw").
    iIntros "Hdying".
    iApply (wp__Py_Dealloc_from _ _ _ _ _ _ None with "Hdealloc [Htype] Hword Hslot Htrace").
    { by iApply (wp_Py_TYPE with "Htype"). }
    iIntros "Hword Hslot Htrace".
    iMod (detach_tuple _ _ _ _ _ _ _ _ _ _ _ _ Hplain Hfixed (proj2 (proj2 Hlast))
      with "Hdying") as "(Hdead & Hspace & Hroots & Hw)".
    have Hlen : Z.of_nat (length (ptr <$> xs)) = n by rewrite length_fmap.
    have Hrange : 1 ≤ Z.of_nat (length (ptr <$> xs)) ≤ 20 by rewrite Hlen.
    iPoseProof (wp_small_tupledealloc e push t interp p (ptr <$> xs) b succ pred P
      Hrange Hb with
      "Htuple Hthreads Hcls Hgc Hp Hspace Hword Hsize Hxs [Hitems Hdead Hroots Hw Htrace Hslot]")
      as "Hrun".
    - iIntros "Hthreads Htail".
      iSpecialize ("Hitems" with "Hdead Hroots Hw Hthreads Htail Htrace Hslot").
      rewrite Hlen. by iEval (rewrite /drop_queue rev_involutive) in "Hitems".
    - by iEval (rewrite Hlen) in "Hrun".
  Qed.
End Drop.
