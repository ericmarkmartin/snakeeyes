From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CPython Require Import ReferenceCounts ReservePool ListRuntime ListRows SizeDispatch.
From SnakeEyes.Examples.ListPop Require Import ReadBounds DeleteTail UseResult Observation
  SelfMeasurement Reappend.
From SnakeEyes.Runtime Require Import Length Effects Mutation.
From SnakeEyes.CPython Require Import ListAllocation ListAppend SizeCode.
Require SnakeEyes.Examples.Length.Code SnakeEyes.Examples.Length.Proof.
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

  Variable effects : sequence_effects Id loc.
  Local Notation owned := (tested_reference γ ptr).
  Local Notation limit := (max_int ssize_t).
  Definition seven : length_value limit := @make_length limit 7 ltac:(done).

  Definition append_seven (_ : addr) (x : Id) :
      effect (sequence_world Id) (length_value limit) loc :=
    λ before out after, ∃ header items,
      payloads before !! x = Some (header, Published ListPayload items) ∧
      append_call (storage_arrays effects) x items before x (Returned tt) after ∧
      after = put_payload before x header (Published ListPayload (items ++ [x])) ∧
      out = Returned seven.

  Definition reentrant_entries env size fn append appenv : iProp Σ :=
    (fntbl_entry size (size_body ObjectSize env) ∗
      fntbl_entry (py_type env) SizeCode.impl_Py_TYPE ∗
      fntbl_entry (fn_loc fn) (Length.Code.impl_client_append_box_length append) ∗
      append_entries appenv append)%I.

  Variable x a b : Id.
  Variable header : sequence_header Id.
  Variable w : sequence_world Id.
  Local Notation short := (shortened x a b header w).
  Definition readded := put_payload short x header (Published ListPayload [a;b;x]).

  Lemma restored :
    consistent w ->
    payloads w !! x = Some (header, Published ListPayload [a;b;x]) ->
    readded = w.
  Proof.
    intros Hconsistent Hrow. have Hobj := Hconsistent _ _ _ Hrow.
    rewrite /readded /shortened /put_payload. destruct w. rewrite /= !insert_insert_eq.
    f_equal.
    - unfold object_heap. apply insert_id. exact Hobj.
    - apply insert_id. exact Hrow.
  Qed.

  (* The dispatcher gives back the row before entering the slot. The
     slot needs the same writable ob_size, and appending self creates a
     new graph edge while the caller still holds its temporary root. *)
  Theorem measure_append env table fn size append appenv :
    fixed_blocks token 32 ->
    reentrant_entries env size fn append appenv -∗
    methods SeqMethods (ptr (sequence_class header)) table -∗
    method SeqMethods table (Some fn) -∗
    measure_on runtime owned (class_slot (sequence_class header) fn) no_missing
      append_seven (pop_self x a b header w) w size.
  Proof.
    iIntros (Hfixed) "(Hsize & Htype & Hfn & Happend) Hmethods Hmethod".
    iIntros (p y mid [_ [[= ->] ->]]) "Hp Hw".
    iDestruct "Hp" as "[[%Hp Hroot] Hbounds]". subst p.
    iDestruct (changed_row with "Hw") as (pool) "(Hlist & Hreserve & Hclose)".
    iPoseProof (observe_method with "Hmethods Hmethod Hlist") as "Haccess".
    iApply (wp_size_dispatch ObjectSize env size (ptr x) (Some fn) _
      with "Htype Hsize Haccess"). iIntros "Hlist".
    iPoseProof ("Hclose" with "Hlist Hreserve") as "Hw".
    iApply (Length.Proof.wp_client_append_box_length with "Hfn").
    have Hrow : payloads short !! x = Some (header, Published ListPayload [a;b]).
    { by rewrite /shortened /put_payload /= lookup_insert decide_True. }
    iPoseProof (wp_reappend token γ η ptr outside resident reserve effects
      append appenv x short header [a;b] Hrow with "Happend Hw") as "H".
    { intros base cap. iIntros "Hslots".
      iDestruct (four_slots token base (ptr <$> [a;b]) cap Hfixed with "Hslots") as %Hcap.
      { intros Hnil. discriminate. }
      by rewrite Hcap. }
    iApply (wp_wand with "H"). iIntros (v) "(%Hv & %Happend & Hw)".
    iLeft. iSplit; first done. iSplit; first by iPureIntro; exists 7%Z.
    iExists 7%Z, None, readded. iSplit; first done. iSplit.
    { iPureIntro. exists (Returned seven). split; last done.
      eapply Dispatch; first apply shortened_slot. by exists header, [a;b]. }
    iSplitL "Hroot Hbounds"; first by iFrame. done.
  Qed.
End Linked.
