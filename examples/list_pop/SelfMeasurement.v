From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CPython Require Import ReferenceCounts ReservePool ListRuntime ListRows SizeDispatch.
From SnakeEyes.Examples.ListPop Require Import Code ReadBounds Linked Protected DeleteTail LastItem UseResult.
From SnakeEyes.Runtime Require Import Length Effects.
From SnakeEyes.CAPI Require Import Indexed Size.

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

  (* The class determines the selected slot. Its behavior is a
     separate argument and can either return or raise. *)
  Definition class_slot (class : Id) (fn : addr) (s : sequence_world Id) y :=
    match payloads s !! y with
    | Some (h, Published ListPayload _) =>
        if decide (sequence_class h = class) then Some fn else None
    | _ => None
    end.

  Definition no_missing (_ : Id) (_ : sequence_world Id) (_ : loc)
    (_ : sequence_world Id) := False.

  Variable effects : sequence_effects Id loc.
  Variable x a b : Id.
  Variable header : sequence_header Id.
  Variable w : sequence_world Id.
  Variable fn : addr.
  Variable invoke : addr -> Id -> effect (sequence_world Id) (length_value (max_int ssize_t)) loc.
  Local Notation short := (shortened x a b header w).
  Local Notation release :=
    (λ y (_ : option loc), on_item_release (protected_effects outside effects) y).
  Local Notation first := (pop_self x a b header w).
  Local Notation selected := (class_slot (sequence_class header) fn).

  Lemma shortened_slot : selected short x = Some fn.
  Proof. by rewrite /class_slot /shortened /put_payload /= lookup_insert !decide_True. Qed.

  Lemma selected_result v :
    (0 < outside x)%nat ->
    measured_post runtime release selected no_missing invoke first w v -∗
    ∃ out after, ⌜size_encoding v out⌝ ∗ ⌜invoke fn x short out after⌝ ∗
      runtime after (Effects.pending out).
  Proof.
    iIntros (Hprotected) "H". iDestruct "H" as (out after Hv Huse) "Hw".
    destruct Huse as (r & mid & (_ & -> & ->) & observed & Hcall & _ & Hstable).
    specialize (Hstable Hprotected). subst after.
    have Hslot := known_slot shortened_slot Hcall.
    iExists out, observed. by iFrame.
  Qed.

  Theorem wp_self_measurement client pop get splice size measure dec p iv :
    (∀ y s, on_item_release effects y s s) ->
    val_to_Z iv ssize_t = Some (-1)%Z ->
    payloads w !! x = Some (header, Published ListPayload [a;b;x]) ->
    fntbl_entry client (impl_client_list_pop_length measure dec pop) -∗
    fntbl_entry pop (impl_client_list_pop get splice size dec) -∗
    pop_reads token γ η ptr outside resident reserve effects get size 2 -∗
    pop_cleanup token γ η ptr outside resident reserve effects dec -∗
    delete_tail runtime receiver splice x a b header w -∗
    measure_on runtime owned selected no_missing invoke first w measure -∗
    receiver p x -∗ runtime w None -∗
    WP call_index client p iv {{ v, receiver p x ∗
      measured_post runtime release selected no_missing invoke first w v }}.
  Proof.
    iIntros (Hsame Hi Hrow)
      "Hclient Hpop Hread Hcleanup Hslice Hmeasure Hp Hw".
    have Hitems : storage_contents ListPayload w x = Some [a;b;x].
    { by rewrite /storage_contents Hrow. }
    iPoseProof (wp_pop_self token γ η ptr outside resident reserve effects x a b header w
      pop get splice size dec p iv Hi Hitems with "Hpop Hread Hslice Hp Hw") as "Hpop".
    iPoseProof (protect_cleanup with "Hcleanup") as "Hcleanup".
    iPoseProof (linked_cleanup token γ η ptr outside resident reserve
      (protected_effects outside effects) dec with "Hcleanup") as "Hdec".
    { intros y s. split; first by apply Hsame. done. }
    iApply (wp_use_result runtime owned release selected no_missing invoke first w
      client pop measure dec p iv _ (receiver p x) Hi with "Hclient Hmeasure Hdec [] Hpop").
    by iApply test_counted.
  Qed.
End Linked.
