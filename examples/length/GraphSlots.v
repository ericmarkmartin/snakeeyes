From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Length Truth ContainerSize Indexed
  SequenceStorage GraphCollection GraphCollectionAPI GraphList GraphListEdit GraphSigned
  SignedScript GraphSize GraphTruth AppendLength AppendTruth ResolvedTruth.
From SnakeEyes.Iris Require Import Contract Effects AppendLength.
From SnakeEyes.CAPI Require Import Unary Size Truth.
From SnakeEyes.CPython Require Import TruthCode TruthOps TruthDispatch Truth SizeDispatch Size
  Payload Container BuiltinLength ListCells ListLength.
From SnakeEyes.Examples.Length Require Import Code AppendLength ResolvedTruth GraphDispatch.
Require SnakeEyes.Examples.Truth.GraphTruth.

Local Notation maximum := (max_int ssize_t).

(* A list subclass can replace only sq_length. The inherited
   mp_length and the exact-list slots all point to list_length. *)
Record entries := Entries {
  list_entry : addr;
  tuple_entry : addr;
  append_len : addr;
  append_truth : addr
}.

Definition method (f : entries) (s : size_slot) :=
  match s with
  | Payload ListPayload | MappingMethod => list_entry f
  | Payload TuplePayload => tuple_entry f
  | SequenceMethod => append_len f
  end.

Section Storage.
  Context `{!refinedcG Σ}.

  (* A list remains writable after an inherited length call. *)
  Definition size_field k p n :=
    match k with
    | ListPayload => list_size_cell p n
    | TuplePayload => var_size p n
    end.

  Definition length_body helpers k addr : iProp Σ :=
    (builtin_helpers helpers (GraphSize.container k) ∗
      fntbl_entry (fn_loc addr) (builtin_body helpers (GraphSize.container k)))%I.

  Lemma read_length helpers k addr p n :
    length_body helpers k addr -∗ reads_size (size_field k p n) (call_ptr (fn_loc addr) p) n.
  Proof.
    iIntros "[Hhelpers Hfn]". destruct k.
    - by iApply (read_list_length_mut helpers with "Hhelpers Hfn").
    - by iApply (read_builtin_length helpers TupleItems with "Hhelpers Hfn").
  Qed.
End Storage.

Section Slots.
  Context `{Countable Id, !refinedcG Σ}.
  Variable cfg : collection_config Id.
  Variable profile : edit_profile cfg.
  Variable f : entries.
  Local Notation state := (queue_state Id).
  Local Notation sq := (AppendLength.callbacks cfg profile maximum report_seven).
  Local Notation mp := (AppendLength.mapping cfg maximum).
  Local Notation valid := SignedScript.available.
  Local Notation lookup := (GraphSize.lookup cfg maximum sq valid).
  Local Notation invoke := (GraphSize.invoke cfg maximum sq mp).
  Local Notation storage := (GraphCollectionAPI.storage cfg).
  Variable runtime : state -> option Id -> iProp Σ.
  Variable receiver : loc -> Id -> iProp Σ.
  Local Notation self := (AppendLength.self_spec cfg profile runtime receiver).
  Local Notation selected protocol slot :=
    (selected_spec runtime receiver (lookup protocol) (Some slot) (invoke slot)
      (size_binding (fn_loc (method f slot)))).

  (* A borrowed field must describe the current graph and restore
     the caller's authority after reading. *)
  Definition fields : iProp Σ :=
    (□ ∀ k p x w xs, ⌜contents storage k w x = Some xs⌝ -∗
      receiver p x -∗ runtime w None -∗
      ⌜Z.of_nat (length xs) <= maximum⌝ ∗ size_field k p (Z.of_nat (length xs)) ∗
      (size_field k p (Z.of_nat (length xs)) -∗ receiver p x ∗ runtime w None))%I.

  Lemma read_slot helpers protocol slot k :
    (forall w x, lookup protocol w x = Some slot -> exists xs, contents storage k w x = Some xs) ->
    (forall w x xs, contents storage k w x = Some xs ->
      invoke slot x w (measured cfg maximum xs) w) ->
    fields -∗ length_body helpers k (method f slot) -∗ selected protocol slot.
  Proof.
    intros Henabled Hresult. iIntros "#Hfields [#Hhelpers #Hfn] !>" (p x w Hselect) "Hp Hw".
    destruct (Henabled w x Hselect) as [xs Hrow].
    iDestruct ("Hfields" $! k p x w xs with "[//] Hp Hw") as "(%Hfit & Hcell & Hclose)".
    destruct (count_fits cfg maximum xs Hfit) as (n & Hn & Hlength).
    have Hcall := Hresult w x xs Hrow. rewrite Hn in Hcall.
    iPoseProof (read_length helpers k (method f slot) p (Z.of_nat (length xs))
      with "[$Hhelpers $Hfn]") as "#Hread".
    iApply ("Hread" with "Hcell"). iIntros (v Hv) "Hcell".
    iExists (Returned n). iSplit; first by rewrite /size_encoding /= Hlength.
    iExists w. iSplit; first done. by iApply "Hclose".
  Qed.

  Lemma payload_slot helpers protocol k :
    fields -∗ length_body helpers k (method f (Payload k)) -∗
    selected protocol (Payload k).
  Proof.
    apply (read_slot helpers protocol (Payload k) k).
    - intros w x. exact (known_payload cfg maximum sq valid protocol w x k).
    - intros w x xs Hrow. by exists xs.
  Qed.

  Lemma mapping_slot helpers protocol :
    fields -∗ length_body helpers ListPayload (list_entry f) -∗
    selected protocol MappingMethod.
  Proof.
    apply (read_slot helpers protocol MappingMethod ListPayload).
    - intros w x Hslot.
      have Hvalid := mapping_selected cfg maximum sq valid protocol w x Hslot.
      unfold SignedScript.available in Hvalid. destruct (SignedScript.target w x) as [[h xs]|] eqn:Ht;
        last discriminate.
      exists xs. exact (public_contents (operations cfg) _ _ _ _ _ (proj1
        (target_exact w x h xs) Ht)).
    - intros w x xs Hrow. by exists xs.
  Qed.

  Lemma sequence_slot protocol append :
    fntbl_entry (fn_loc (append_len f)) (impl_client_append_box_length append) -∗
    self append -∗ selected protocol SequenceMethod.
  Proof.
    iIntros "Hfn Happend".
    iPoseProof (AppendLength.slot_contract cfg profile runtime receiver _ _
      with "Hfn Happend") as "#Hslot".
    iIntros "!>" (p x w Hselect) "Hp Hw".
    have Hvalid := sequence_selected cfg maximum sq valid protocol w x Hselect.
    by iApply ("Hslot" $! p x w with "[//] Hp Hw").
  Qed.

  Definition handlers helpers append : iProp Σ :=
    (fields ∗ length_body helpers ListPayload (list_entry f) ∗
      length_body helpers TuplePayload (tuple_entry f) ∗
      fntbl_entry (fn_loc (append_len f)) (impl_client_append_box_length append) ∗
      self append)%I.

  Lemma all_slots helpers append :
    handlers helpers append -∗ □ ∀ protocol slot, selected protocol slot.
  Proof.
    iIntros "(#Hfields & #Hlist & #Htuple & #Hfn & #Happend) !>" (protocol [k| |]).
    - destruct k.
      + iApply (payload_slot helpers protocol ListPayload with "Hfields Hlist").
      + iApply (payload_slot helpers protocol TuplePayload with "Hfields Htuple").
    - iApply (sequence_slot protocol append with "Hfn Happend").
    - iApply (mapping_slot helpers protocol with "Hfields Hlist").
  Qed.

  Theorem size_handlers helpers append :
    handlers helpers append -∗
    length_entries cfg sq valid mp (method f) runtime receiver.
  Proof.
    iIntros "H".
    iPoseProof (all_slots helpers append with "H") as "#Hslots".
    iIntros "!>" ([|] s).
    - iPoseProof ("Hslots" $! SequenceSize s) as "H". iExact "H".
    - iPoseProof ("Hslots" $! MappingSize s) as "H". iExact "H".
  Qed.

  Variable enabled : state -> Id -> bool.
  Local Notation marked := (λ _ : Id, @None bool).
  Local Notation test := (AppendTruth.has_bool enabled).
  Local Notation predicate := (AppendTruth.predicate cfg profile).

  Lemma boolean_slot append :
    fntbl_entry (fn_loc (append_truth f)) (impl_client_append_box_truth append) -∗
    self append -∗ ResolvedTruth.predicate cfg sq valid marked test predicate
      (append_truth f) runtime receiver.
  Proof.
    iIntros "Hfn Happend".
    iPoseProof (Truth.GraphTruth.slot_contract cfg profile runtime receiver _ _
      with "Hfn Happend") as "#Hslot".
    iIntros "!>" (p x w Hsel) "Hp Hw".
    injection Hsel as Hsel.
    have Hroute := proj1 (Runtime.ResolvedTruth.selected_bool cfg maximum sq valid
      marked test w x Predicate) Hsel.
    apply (chooses_bool cfg maximum sq valid marked test) in Hroute as
      [_ [[b [Hbad _]] | (_ & Hvalid & _)]]; first discriminate.
    apply andb_true_iff in Hvalid as [_ Hvalid].
    by iApply ("Hslot" $! p x w with "[//] Hp Hw").
  Qed.

  (* The append contract is shared by two generated method bodies,
     even when those bodies return different answers on success. *)
  Definition installation helpers append tenv truth : iProp Σ :=
    (handlers helpers append ∗
     tables cfg sq valid marked test (append_truth f) (method f) runtime receiver tenv ∗
     fntbl_entry (fn_loc (append_truth f)) (impl_client_append_box_truth append) ∗
     fntbl_entry truth (truth_body tenv) ∗
     fntbl_entry (type_api tenv) TruthCode.impl_Py_TYPE)%I.

  Lemma install helpers append tenv truth :
    installation helpers append tenv truth -∗
    truth_resources cfg sq valid marked test predicate (append_truth f) (method f)
      runtime receiver tenv truth ∗ length_entries cfg sq valid mp (method f) runtime receiver.
  Proof.
    iIntros "(Hmethods & Htables & Hbool & Htruth & Htype)".
    iDestruct "Hmethods" as "(Hcells & Hlist & Htuple & Hlen & #Happend)".
    iSplitR "Hcells Hlist Htuple Hlen".
    - iFrame "Htables Htruth Htype". by iApply (boolean_slot with "Hbool Happend").
    - by iApply (size_handlers helpers append with "[$]").
  Qed.
End Slots.
