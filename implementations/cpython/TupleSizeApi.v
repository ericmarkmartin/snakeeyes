From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CPython Require Import ReferenceCounts ReservePool ListRuntime.
From SnakeEyes.Runtime Require Import Length ContainerSize.
Require SnakeEyes.Runtime.GraphTuple.
From SnakeEyes.CAPI Require Import Unary ContainerSize.
From SnakeEyes.CPython Require Import Fields SizeDispatch SequenceCheck Payload FeatureSizes Container TupleReadLoans.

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
  Variable q : Qp.
  Variable h : sequence_header Id.
  Variable ys : list Id.
  Variable flags : Z.
  Local Notation reader := (tuple_reader γ η ptr resident q h ys flags).

  Definition tuple_size_view : container_view (sequence_world Id) Id (max_int ssize_t) :=
    λ kind w x, match kind with
    | TupleItems => storage_contents TuplePayload w x ≫= GraphTuple.checked_count (max_int ssize_t)
    | _ => None
    end.

  Lemma tuple_size_represented p x w err :
    reader p x -∗ runtime w err -∗
    ⌜∃ len, tuple_size_view TupleItems w x = Some len ∧ length_Z len = Z.of_nat (length ys)⌝.
  Proof.
    iIntros "(_ & Hpub & _ & _ & _ & _ & Hsize & _) (%roots & %pool & _ & Hseq & _)".
    iDestruct (payload_lookup with "Hseq Hpub") as %Hrow.
    iDestruct "Hsize" as "(_ & _ & %frac & %v & %Hv & _)".
    have Hrange := val_to_Z_in_range _ _ _ Hv.
    iPureIntro. rewrite /tuple_size_view /storage_contents Hrow /= initialized_full /=.
    rewrite /GraphTuple.checked_count.
    destruct (decide _); first by eexists. destruct Hrange. lia.
  Qed.

  (* Lend read-only type data to the existing PyTuple_Size proof. The
     retained fractions keep the exact receiver class and flags known.
     The publication, size and inline array keep their original shares. *)
  Lemma tuple_feature_loan p t :
    feature flags (1 ≪ 26) = true -> object_type p t -∗ type_flags t flags -∗
    has_feature p 26 ∗ object_type p t ∗ type_flags t flags.
  Proof.
    iIntros (Hflags) "(#Hp & %Ha & %u & [Htype Htype']) (#Ht & %Hb & %v & %z & %Hz & [Hf Hf'])".
    iAssert (object_type p t ∗ object_type p t)%I with "[Htype Htype']" as "[Htype Htype']".
    { iSplitL "Htype"; iFrame "Hp"; iSplit; [done|iExists (u/2)%Qp; done|done|iExists (u/2)%Qp; done]. }
    iAssert (type_flags t flags ∗ type_flags t flags)%I with "[Hf Hf']" as "[Hf Hf']".
    { iSplitL "Hf"; iFrame "Ht".
      - iSplit; first done. iExists (v/2)%Qp, z. by iFrame.
      - iSplit; first done. iExists (v/2)%Qp, z. by iFrame. }
    iSplitL "Htype Hf"; last by iFrame. iExists t, flags. by iFrame.
  Qed.

  Lemma tuple_payload_heap env :
    ⊢ payload_heap tuple_size_view runtime reader env TupleItems.
  Proof.
    iIntros "!>" (p x w len Hlen) "Hp Hw".
    iDestruct (tuple_size_represented with "Hp Hw") as %(n & Hn & Hsize).
    rewrite Hn in Hlen. injection Hlen as <-. rewrite Hsize.
    iDestruct "Hp" as "(Hp & Hpub & %Hflag & Hb & Htype & Hflags & Hn & Harray)".
    iDestruct (tuple_feature_loan _ _ Hflag with "Htype Hflags") as "(Hcheck & Htype & Hflags)".
    iSplitL "Hcheck Hn"; first by iFrame.
    iIntros "[_ Hn]". by iFrame.
  Qed.

  Theorem wp_tuple_size env api :
    payload_helpers env TupleItems -∗ fntbl_entry api (container_body env TupleItems) -∗
    container_size_spec tuple_size_view runtime reader TupleItems api.
  Proof.
    iIntros "Hhelpers Hapi". iApply (wp_container_export with "[] Hhelpers Hapi").
    by iApply tuple_payload_heap.
  Qed.

  Theorem wp_client_tuple_size env api client p x w :
    payload_helpers env TupleItems -∗ fntbl_entry api (container_body env TupleItems) -∗
    fntbl_entry client (container_client TupleItems api) -∗ reader p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v ssize_t = Some (Z.of_nat (length ys))⌝ ∗
      reader p x ∗ runtime w None }}.
  Proof.
    iIntros "Hhelpers Hapi Hclient Hp Hw".
    iDestruct (tuple_size_represented with "Hp Hw") as %(len & Hlen & Hsize).
    iPoseProof (wp_linked_container tuple_size_view runtime reader env TupleItems api client
      with "[] Hhelpers Hapi Hclient") as "#Hrun"; first by iApply tuple_payload_heap.
    rewrite -Hsize. by iApply ("Hrun" $! p x w len Hlen with "Hp Hw").
  Qed.
End Size.
