From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CPython Require Import ReservePool ListRuntime.
From SnakeEyes.CAPI Require Import Indexed Reference.
From SnakeEyes.Examples.ListPop Require Import Code ReadBounds Linked DeleteTail Hit.

Section Linked.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation receiver := (list_handle γ ptr resident).
  Local Notation owned := (tested_reference γ ptr).
  Variable effects : sequence_effects Id loc.
  Variable x a b : Id.
  Variable header : sequence_header Id.
  Variable w : sequence_world Id.

  (* These two calls are the only reads performed on the known-hit
     path. No hypothesis here covers an out-of-bounds strong read. *)
  Definition last_reads := hit_reads token γ η ptr outside resident reserve x x w 2%Z.

  Lemma specialize_last get size :
    storage_contents ListPayload w x = Some [a;b;x] ->
    pop_reads token γ η ptr outside resident reserve effects get size 2 -∗ last_reads get size.
  Proof.
    iIntros (Hitems) "Hread". iDestruct (linked_reads with "Hread") as "[$ Hget]".
    iIntros (p iv Hi) "Hp Hw".
    iPoseProof ("Hget" $! p iv [a;b;x] x w with "[//] [//] Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hstep) "H".
    inversion Hstep as [y Hhit|e last Hmiss]; last discriminate. subst out after.
    injection Hhit as <-. by iDestruct "H" as "(_ & $ & $)".
  Qed.

  (* Keep the strong result through the call that removes its own
     incoming edge. It is independent of the original argument. *)
  Theorem wp_pop_self_at client get splice size dec p iv :
    val_to_Z iv ssize_t = Some (-1)%Z ->
    storage_contents ListPayload w x = Some [a;b;x] ->
    fntbl_entry client (impl_client_list_pop get splice size dec) -∗
    last_reads get size -∗
    delete_tail runtime receiver splice x a b header w -∗ receiver p x -∗ runtime w None -∗
    WP call_index client p iv {{ v, receiver p x ∗
      object_post runtime owned (pop_self x a b header w w) v }}.
  Proof.
    iIntros (Hi Hitems) "Hfn Hread Hslice Hp Hw".
    iApply (wp_pop_hit token γ η ptr outside resident reserve x x w (shortened x a b header w)
      2%Z client get splice size dec p iv [a;b;x] (-1)%Z Hi eq_refl Hitems eq_refl
      with "Hfn Hread [Hslice] Hp Hw").
    iIntros (addr q i j Hlo Hhi) "Hp Hy Hw".
    iApply (wp_wand with "(Hslice [//] [//] Hp Hw)").
    iIntros (v) "($ & $ & $)". done.
  Qed.

  Theorem wp_pop_self client get splice size dec p iv :
    val_to_Z iv ssize_t = Some (-1)%Z ->
    storage_contents ListPayload w x = Some [a;b;x] ->
    fntbl_entry client (impl_client_list_pop get splice size dec) -∗
    pop_reads token γ η ptr outside resident reserve effects get size 2 -∗
    delete_tail runtime receiver splice x a b header w -∗ receiver p x -∗ runtime w None -∗
    WP call_index client p iv {{ v, receiver p x ∗
      object_post runtime owned (pop_self x a b header w w) v }}.
  Proof.
    iIntros (Hi Hitems) "Hfn Hread Hslice Hp Hw".
    iApply (wp_pop_self_at _ _ _ _ _ _ _ Hi Hitems with "Hfn [Hread] Hslice Hp Hw").
    by iApply (specialize_last _ _ Hitems).
  Qed.
End Linked.
