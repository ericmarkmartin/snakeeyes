From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Length ContainerSize SequenceStorage.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import SizeCode SizeDispatch Payload Container BuiltinLength
  ListCells ListResizeFrame ListRows.

Local Open Scope string_scope.

Section Dispatch.
  Context `{!refinedcG Σ}.

  (* Preserve the full writable ob_size cell through both helper calls. *)
  Lemma read_list_length_mut helpers api p n :
    builtin_helpers helpers ListItems -∗
    fntbl_entry api (builtin_body helpers ListItems) -∗
    reads_size (list_size_cell p n) (call_ptr api p) n.
  Proof.
    iIntros "[Hsize Hcache] Hfn".
    iApply (read_forwarded_size "a" with "Hfn").
    iPoseProof (read_list_size _ p n with "Hsize") as "#Hread".
    iApply (read_cached_from "list" with "Hread Hcache"). discriminate.
  Qed.

  (* This applies to any selected sequence slot proved to read its
     result while returning the caller's resources. *)
  Lemma read_selected_size env size fn p t table n P :
    fntbl_entry size (size_body ObjectSize env) -∗
    fntbl_entry (py_type env) SizeCode.impl_Py_TYPE -∗
    reads_size P (call_ptr (fn_loc fn) p) n -∗
    reads_size (method_view SeqMethods p t table (Some fn) ∗ P)
      (call_ptr size p) n.
  Proof.
    iIntros "#Hsize #Htype #Hread !>" (Φ) "[Hview HP] HΦ".
    iApply (wp_size_dispatch ObjectSize env size p (Some fn)
      (method_view SeqMethods p t table (Some fn)) with "Htype Hsize [Hview]").
    { iExists t, table. iFrame. eauto. }
    iIntros "Hview". iApply ("Hread" with "HP"). iIntros (v Hv) "HP".
    iSplit; first by iPureIntro; exists n.
    by iApply ("HΦ" with "[] [$Hview $HP]").
  Qed.

  Definition list_length_entries env helpers size fn : iProp Σ :=
    (fntbl_entry size (size_body ObjectSize env) ∗
      fntbl_entry (py_type env) SizeCode.impl_Py_TYPE ∗
      builtin_helpers helpers ListItems ∗
      fntbl_entry (fn_loc fn) (builtin_body helpers ListItems))%I.
End Dispatch.

Section Stored.
  Context `{Countable Id, !refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable ptr : Id -> loc.

  Theorem read_stored_size env helpers size fn table x header items :
    list_length_entries env helpers size fn -∗
    reads_size (stored_list token ptr x header items ∗
      methods SeqMethods (ptr (sequence_class header)) table ∗
      method SeqMethods table (Some fn))
      (call_ptr size (ptr x)) (Z.of_nat (length items)).
  Proof.
    iIntros "(#Hsize & #Htype & #Hhelpers & #Hfn)".
    iPoseProof (read_list_length_mut _ _ (ptr x) (Z.of_nat (length items))
      with "Hhelpers Hfn") as "#Hread".
    iPoseProof (read_selected_size _ _ _ _ (ptr (sequence_class header)) table
      with "Hsize Htype Hread") as "#Hdispatch".
    iIntros "!>" (Φ) "(Hlist & Hmethods & Hmethod) HΦ".
    iDestruct "Hlist" as (base cap flags Hflags)
      "(Hobj & Hflag & (Hcell & Hcap & Hitems) & Hslots)".
    iApply ("Hdispatch" with "[$Hobj $Hmethods $Hmethod $Hcell]").
    iIntros (v Hv) "[(Hobj & Hmethods & Hmethod) Hcell]".
    iApply ("HΦ" with "[] [$Hmethods $Hmethod Hobj Hflag Hcell Hcap Hitems Hslots]"); first done.
    iExists base, cap, flags. by iFrame.
  Qed.
End Stored.
