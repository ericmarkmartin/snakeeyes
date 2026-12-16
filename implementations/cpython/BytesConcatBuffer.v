From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects BufferExports BufferAccess.
From SnakeEyes.Iris Require Import Contract Ownership BufferExports BufferAccess.
From SnakeEyes.CAPI Require Import Unary BufferLayout BufferAccess.
From SnakeEyes.CPython Require Import ReleaseCode BufferCode BufferGetFrame BufferFillFrame
  BytesHeap BytesOwner BytesSimple ByteArrayConcatFrame ByteArrayConcatLength
  ByteArrayConcatRelease ByteArrayConcatGet ConcatExport.

Local Open Scope Z_scope.

Section Buffer.
  Context `{Countable Id, !objectsG Σ Id, !refinedcG Σ, !ghost_mapG Σ nat (export_view Id Id)}.
  Variable d : bytes_description Id.
  Variable γ : object_names.
  Variable κ : gname.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable f : bytes_get_link.
  Local Notation fmt := (fill_fmt (bytes_fill_env f)).
  Local Notation receiver := (bytes_receiver d γ ptr).
  Local Notation rest := (λ _ (_ : option unit), emp%I).
  Implicit Types (yes no Q : iProp Σ).

  (* The ambient error indicator belongs to the constructor's services.
     No simple bytes export can raise or call an object finalizer here. *)
  Definition bc_heap w := bytes_runtime (T:=nat) d γ κ ptr outside rest fmt w None.

  Definition bc_export p x :=
    concat_export ptr (bytes_start ptr) (bytes_auxiliary (T:=nat) d) (export_ticket γ κ)
      x x (bytes_count d x) true p.

  Definition bc_buffer_code b :=
    (⌜ac_get b = bytes_get f⌝ ∗ bytes_get_code d f ∗
      ∃ dec check dealloc,
        fntbl_entry (ac_release b) (impl_PyBuffer_Release dec (get_type (bytes_get_env f))) ∗
        fntbl_entry dec (impl_Py_DECREF dealloc check) ∗
        fntbl_entry check impl_snakeeyes_immortal_bit)%I.

  Lemma bc_get_bytes_view b h p x w yes no :
    bc_buffer_code b -∗ receiver h x -∗ bc_heap w -∗ view_space p -∗
    (receiver h x -∗ bc_heap w -∗ bc_export p x -∗ yes) -∗
    ac_acquire b h p yes no.
  Proof.
    iIntros "(%Hapi & Hget & _) Hh Hw Hp Hnext".
    iDestruct (known_bytes with "Hh Hw") as %(_ & Hx & _).
    iPoseProof (wp_bytes_simple_get (T:=nat) d γ κ ptr outside rest f
      (λ _ _ _ _, True) (λ _ _ _ _, False) with "Hget") as "#Hapi".
    rewrite /ac_acquire Hapi. iApply (wp_wand with "(Hapi Hh Hp Hw)").
    iIntros (v) "(%out & %Hv & Hh & %after & %Hacquire & Hw & Hview)".
    destruct (bytes_simple d _ _ x _ _ _ Hx Hacquire)
      as (i & -> & Hprovider & Hcontent & ->).
    iExists 0. iSplit; first done. rewrite bool_decide_false; last naive_solver.
    iApply ("Hnext" with "Hh Hw"). iExists i. by iFrame.
  Qed.

  Lemma bc_get_bytes b h p x w yes no :
    bc_buffer_code b -∗ receiver h x -∗ bc_heap w -∗ ac_unused p -∗
    (receiver h x -∗ bc_heap w -∗ bc_export p x -∗ yes) -∗
    ac_acquire b h p yes no.
  Proof.
    iIntros "Hcode Hh Hw Hp Hnext".
    iPoseProof (reuse_unused with "Hp") as "Hp".
    by iApply (bc_get_bytes_view with "Hcode Hh Hw Hp Hnext").
  Qed.

  Lemma bc_release_bytes b p x w Q :
    bc_buffer_code b -∗ root γ x -∗ bc_export p x -∗ bc_heap w -∗
    (root γ x -∗ bc_heap w -∗ Q) -∗
    WP call_ptr (ac_release b) p {{ _, view_space p ∗ Q }}.
  Proof.
    iIntros "(_ & Hget & Hdrop) Hroot Hview Hw Hnext".
    iDestruct "Hget" as "(_ & Htype & _)".
    iDestruct "Hdrop" as (dec check dealloc) "(Hrelease & Hdec & Hcheck)".
    iPoseProof (wp_bytes_owner_release (T:=nat) d γ κ ptr outside rest fmt x
      with "Hrelease Htype Hdec Hcheck") as "#Hcall".
    iEval (unfold bc_export) in "Hview".
    iDestruct "Hview" as (i [Howner Hcontents]) "[Hfields Hticket]".
    iCombine "Hroot Hw" as "Hw".
    iEval (rewrite /bc_heap (keep_reference (T:=nat) d γ κ ptr outside rest fmt x)) in "Hw".
    iPoseProof ("Hcall" $! p i w None with "[$Hfields $Hticket] Hw") as "Hrun".
    { by rewrite /registration /= Howner. }
    iApply (wp_wand with "Hrun"). iIntros (v) "(Hp & %after & %Hrelease & Hw)".
    destruct Hrelease as (next & Hhook & [->|[_ []]]).
    change (next = w) in Hhook. subst next.
    iEval (rewrite -(keep_reference (T:=nat) d γ κ ptr outside rest fmt x)) in "Hw".
    iDestruct "Hw" as "[Hroot Hw]". iSplitL "Hp"; first by iApply reuse_view.
    by iApply ("Hnext" with "Hroot Hw").
  Qed.
  Lemma bc_close_bytes b p x w Q :
    0 ≤ bytes_count d x ->
    bc_buffer_code b -∗ root γ x -∗ bc_export p x -∗ bc_heap w -∗
    (root γ x -∗ bc_heap w -∗ Q) -∗ ac_close b p Q.
  Proof.
    iIntros (Hlen) "Hcode Hroot Hview Hw Hnext".
    iEval (unfold bc_export) in "Hview".
    iDestruct (concat_export_length with "Hview") as "[Hlen Hrestore]".
    iApply (ac_active with "Hlen"); first lia. iIntros "Hlen".
    by iApply (bc_release_bytes with "Hcode Hroot (Hrestore Hlen) Hw Hnext").
  Qed.
End Buffer.
