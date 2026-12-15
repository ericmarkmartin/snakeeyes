From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CPython Require Import ReferenceCounts ReservePool ListRuntime.
From SnakeEyes.Runtime Require Import Length ContainerSize.
Require SnakeEyes.Runtime.GraphTuple.
From SnakeEyes.CAPI Require Import Unary ContainerSize.
From SnakeEyes.CPython Require Import ListRows ListSize Container.

Local Open Scope Z_scope.

Section Size.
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

  (* Read the same row used by strong indexing, insertion and update.
     The length of an overriding subclass still comes from its payload. *)
  Definition list_size_view : container_view (sequence_world Id) Id (max_int ssize_t) :=
    λ kind w x, match kind with
    | ListItems => storage_contents ListPayload w x ≫= GraphTuple.checked_count (max_int ssize_t)
    | _ => None
    end.

  Lemma list_size_represented w x items err :
    storage_contents ListPayload w x = Some items ->
    runtime w err -∗
    ⌜∃ len, list_size_view ListItems w x = Some len ∧ length_Z len = Z.of_nat (length items)⌝.
  Proof.
    iIntros (Hitems) "Hw".
    iDestruct "Hw" as (roots pool Hr) "(_ & _ & _ & Hrows & _)".
    iDestruct (open_list_row _ _ _ _ _ _ _ Hitems with "Hrows") as (header Hrow)
      "(_ & Hentry & _)".
    iDestruct "Hentry" as (base cap flags Hflag) "(_ & _ & _ & Hslots)".
    iDestruct (list_slots_succ_bound with "Hslots") as %Hbound.
    rewrite length_fmap in Hbound. iPureIntro.
    rewrite /list_size_view Hitems /= /GraphTuple.checked_count.
    destruct (decide _); first by eexists. change (max_int ssize_t) with (max_int i64) in *. lia.
  Qed.

  (* Use the mutable read rule so that a caller may still resize the list. *)
  Theorem wp_list_size env api :
    payload_helpers env ListItems -∗ fntbl_entry api (container_body env ListItems) -∗
    container_size_spec list_size_view runtime receiver ListItems api.
  Proof.
    iIntros "#(Htype & Htest & Hsize & Hcache) #Hapi !>" (p x w len Hlen) "Hp Hw".
    rewrite /list_size_view in Hlen.
    destruct (storage_contents ListPayload w x) as [items|] eqn:Hitems; last discriminate.
    rewrite /= /GraphTuple.checked_count in Hlen.
    destruct (decide _) as [Hbound|]; last discriminate. injection Hlen as <-.
    iDestruct "Hw" as (roots pool Hr) "(Hseq & Hcounts & Hupper & Hrows & Hreserve)".
    iDestruct (list_handle_live _ _ _ _ _ _ _ _ Hr with "Hseq Hp") as %[-> _].
    iDestruct (open_list_row _ _ _ _ _ _ _ Hitems with "Hrows") as (header Hrow)
      "(Hpub & Hentry & Hrest)".
    iDestruct "Hentry" as (base cap flags Hflag)
      "(Hobj & Hflags & (Hn & Hcap & Hitems) & Hslots)".
    iPoseProof (read_PyList_Size_mut api (payload_feature env) (payload_type env)
      (list_fn env) (size_fn env) (filename env ListItems) (bad_call env)
      (ptr x) (Z.of_nat (length items)) (ptr (sequence_class header)) flags Hflag
      with "Htype Htest Hsize Hcache Hapi") as "#Hread".
    iApply ("Hread" with "[$Hobj $Hflags $Hn]"). iIntros (v Hv) "((Hobj & Hflags) & Hn)".
    iSplit; first done. iFrame "Hp". iExists roots, pool. iFrame. iSplit; first done.
    iApply (close_list_row _ _ _ _ _ _ _ _ Hrow with "Hpub [Hobj Hflags Hn Hcap Hitems Hslots] Hrest").
    iExists base, cap, flags. by iFrame.
  Qed.
End Size.
