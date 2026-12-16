From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Construction SequenceStorage
  Result OccupiedTuple.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Ternary Binary Indexed Array Reference.
From SnakeEyes.CPython Require Import SequenceCheck ReservePool ListRows ListRuntime
  TupleCollectModel TupleCommit TuplePrivate TupleSetFrame TupleSet TupleFill TuplePublish
  DropContinuation TupleReentry TupleDisplace IndexReadApi.
From SnakeEyes.Examples.Construction Require Import Code Observer.

Local Open Scope Z_scope.

Section Observer.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Variable effects : sequence_effects Id loc.
  Local Notation rows := (list_rows token γ η ptr).
  Local Notation zero := (dying γ η ptr outside resident reserve rows).
  Local Notation cls := (family_class effects TuplePayload).
  Local Notation stage := (OccupiedTuple.complete effects).
  Implicit Types (w mid : sequence_world Id) (x old y : Id) (xs ys : list Id) (flags : Z).

  Local Notation installed := (installed_row γ η ptr effects).

  Definition observed (cell : loc) y :=
    (∃ v, cell ↦ v ∗ ⌜val_to_loc v = Some (ptr y)⌝)%I.

  (* The capsule's two raw addresses are borrowed for this synchronous
     callback. The tuple getter, pointer write and ownership restoration
     are proved independently of the chosen capsule representation. *)
  Lemma wp_observe client ctx payload env get cell old w x ys y flags (R : iProp Σ) :
    at_index ys 0 = Some y -> feature flags (1 ≪ 26) = true ->
    fntbl_entry client (impl_client_tuple_observer ctx payload get) -∗
    cell ↦|void*| -∗
    WP call_ptr ctx (ptr old) {{ c, ⌜c = val_of_loc cell⌝ ∗
      WP call_pair payload (ptr old) NULL_loc {{ p, ⌜p = val_of_loc (ptr x)⌝ ∗ R }} }} -∗
    read_entries TupleBorrow env get -∗ installed x ys flags -∗ zero old w None -∗
    WP call_ptr client (ptr old) {{ _,
      observed cell y ∗ R ∗ installed x ys flags ∗ zero old w None }}.
  Proof.
    iIntros (Hhit Hflag) "Hclient Hcell Hcapsule Hget (Hflags & Hready & Hroot) Hw".
    iPoseProof (wp_observer_calls client ctx payload get (ptr old) cell (ptr x)
      (λ v, ⌜val_to_loc v = Some (ptr y)⌝ ∗ R ∗ installed x ys flags ∗ zero old w None)%I
      with "Hclient Hcell [Hcapsule Hget Hflags Hready Hroot Hw]") as "H".
    { iApply (wp_wand with "Hcapsule"). iIntros (c) "[-> Hptr]". iSplit; first done.
      iApply (wp_wand with "Hptr"). iIntros (p) "[-> HR]". iSplit; first done.
      iPoseProof (wp_reentrant_get γ η ptr outside resident reserve rows effects old env
        get (i2v 0 ssize_t) 0 x ys y flags w eq_refl Hhit Hflag with
        "Hget Hflags Hready Hw") as "H".
      iApply (wp_wand with "H"). iIntros (v) "(%Hv & Hflags & Hready & Hw)".
      iFrame "HR Hw". iSplit; first by iPureIntro; exists (ptr y); apply Hv.
      iSplit; first by iPureIntro; apply Hv. by iFrame. }
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (r) "(Hcell & %Hv & HR & Hrow & Hw)".
    iFrame "HR Hrow Hw". iExists r. by iFrame.
  Qed.
End Observer.
