From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.Runtime Require Import ContainerSize.
From SnakeEyes.CAPI Require Import Indexed Array Reference.
From SnakeEyes.CPython Require Import ReservePool ListRuntime Container IndexedCode IndexError
  IndexReadApi ListReadApi ListSizeApi.
From SnakeEyes.Examples.ListPop Require Import Code ReadBounds Hit FastServices.

Section Entries.
  Context `{!refinedcG Σ}.

  Definition generated_reads get size : iProp Σ :=
    (∃ se env, payload_helpers se ListItems ∗
      fntbl_entry size (container_body se ListItems) ∗
      read_entries ListStrong env get ∗ fntbl_entry (idx_valid env) impl_valid_index)%I.

  (* The same function table serves all three length methods. No read
     error, allocation failure or deallocation service is required for
     the hit, deletion and temporary release steps. *)
  Definition generated_calls client measure : iProp Σ :=
    (∃ pop get splice size dec,
      fntbl_entry client (impl_client_list_pop_length measure dec pop) ∗
      fntbl_entry pop (impl_client_list_pop get splice size dec) ∗
      generated_reads get size ∗ fast_delete splice dec)%I.
End Entries.

Section Linked.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Variable effects : sequence_effects Id loc.
  Variable x : Id.
  Variable w : sequence_world Id.

  Lemma read_selected_hit get size items i y :
    storage_contents ListPayload w x = Some items -> at_index items i = Some y ->
    generated_reads get size -∗ hit_reads token γ η ptr outside resident reserve x y w i get size.
  Proof.
    iIntros (Hitems Hhit) "Hread".
    iDestruct "Hread" as (se env) "(Hhelpers & Hsize & Hget & Hvalid)".
    iSplitL "Hhelpers Hsize"; first by iApply (wp_list_size with "Hhelpers Hsize").
    iIntros (p iv Hi) "Hp Hw".
    iPoseProof (wp_list_read_nonnegative_hit token γ η ptr outside resident reserve effects
      ListStrong env get p iv items x w i y eq_refl Hi Hitems Hhit
      with "Hget Hvalid Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hstep) "H".
    inversion Hstep as [z Hgot|e last Hmiss]; last congruence. subst out after.
    rewrite Hhit in Hgot. injection Hgot as <-.
    iDestruct "H" as "(_ & Href & Hw)". iDestruct "Href" as (q Hq) "Hy".
    iPoseProof (counted_bounds with "Hy Hw") as "#Hbounds".
    iFrame "Hw". iExists q. iFrame "Hy Hbounds". done.
  Qed.
End Linked.
