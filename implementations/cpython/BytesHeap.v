From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects BufferExports BufferAccess.
From SnakeEyes.Iris Require Import Contract Ownership BufferExports BufferAccess.
From SnakeEyes.CAPI Require Import BufferAccess.
From SnakeEyes.CPython Require Import Fields Payload SizeDispatch ReferenceCounts
  BufferCode BufferMethods BufferRegistration BufferFillOwner BufferInstall BufferFillExport.

Local Open Scope string_scope.

(* A fixed choice of immutable bytes objects in a larger object heap.
   Other live objects need only the surrounding runtime's resources. *)
Record bytes_description (Id : Type) := BytesDescription {
  is_bytes : Id -> bool;
  bytes_count : Id -> Z;
  bytes_type : loc;
  bytes_table : loc;
  bytes_slot : addr;
}.
Arguments is_bytes {Id} _.
Arguments bytes_count {Id} _.
Arguments bytes_type {Id} _.
Arguments bytes_table {Id} _.
Arguments bytes_slot {Id} _.

Definition bytes_start {Id} (ptr : Id -> loc) x := ptr x +ₗ 32.

Section Model.
  Context {W Id T E : Type}.
  Variable d : bytes_description Id.
  Variable fail : buffer_error -> W -> E -> W -> Prop.
  Variable drop : Id -> option E -> W -> W -> Prop.

  Definition bytes_model : access_model W Id Id unit T E :=
    AccessModel W Id Id unit T E (λ _ x, if is_bytes d x then Some tt else None)
      (λ _ x flags, filled_export fail x x (bytes_count d x) true flags)
      fail (λ _ _, None) (λ _ _ _ _ _, False) drop.

  (* For the simple request the slot cannot reject the flags or
     fail during the read-only check. *)
  Lemma bytes_simple x w out after :
    is_bytes d x = true -> acquire bytes_model x 0 w out after ->
    ∃ i, out = Returned i ∧ provider i = x ∧
      contents i = byte_buffer x (bytes_count d x) true 0 ∧ after = w.
  Proof.
    intros Hx [Hout _]. cbn [bytes_model get_slot get_effect] in Hout.
    rewrite Hx in Hout. destruct out as [i|e].
    - destruct Hout as [[_ ->] Hi]. exists i. rewrite Hi. done.
    - destruct Hout as [Hbad _]. discriminate.
  Qed.
End Model.

Section Heap.
  Context {E : Type}
    `{Countable Id, Countable T, !objectsG Σ Id, !refinedcG Σ,
      !ghost_mapG Σ T (export_view Id Id)}.
  Variable d : bytes_description Id.
  Variable γ : object_names.
  Variable κ : gname.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable rest : object_heap Id -> option E -> iProp Σ.
  Variable fmt : loc.

  Definition bytes_receiver h x : iProp Σ :=
    (⌜is_bytes d x = true⌝ ∗ counted_receiver γ ptr h x)%I.

  Definition bytes_auxiliary p (i : issued T Id Id) : iProp Σ :=
    (⌜is_bytes d (provider i) = true⌝ ∗ installed_fields shareable_string p i)%I.

  Definition bytes_object x : iProp Σ :=
    (⌜(ptr x).2 ≠ 0 ∧ (0 <= bytes_count d x)%Z⌝ ∗ loc_in_bounds (ptr x) 33 ∗
      object_type (ptr x) (bytes_type d) ∗ var_size (ptr x) (bytes_count d x))%I.

  Definition bytes_cell x (entry : option (object_record Id)) : iProp Σ :=
    match entry with
    | Some _ => if is_bytes d x then bytes_object x else emp%I
    | None => emp%I
    end.

  Definition bytes_slots : iProp Σ :=
    (ptr_field (bytes_type d) struct__typeobject "tp_as_buffer" (bytes_table d) ∗
      nullable_method (bytes_table d) struct_buffer "bf_getbuffer" (Some (bytes_slot d)) ∗
      nullable_method (bytes_table d) struct_buffer "bf_releasebuffer" None)%I.

  Definition bytes_state w err : iProp Σ :=
    (bytes_slots ∗ ([∗ map] x ↦ entry ∈ w, bytes_cell x entry) ∗ rest w err)%I.

  Definition bytes_runtime :=
    registered_runtime (T:=T) (B:=Id) γ κ ptr outside (format_runtime bytes_state fmt).

  Lemma open_bytes w err x :
    is_bytes d x = true -> live w x ->
    bytes_runtime w err -∗ bytes_object x ∗ bytes_slots ∗
      (bytes_object x -∗ bytes_slots -∗ bytes_runtime w err).
  Proof.
    iIntros (Hx [o Ho]) "Hw".
    iDestruct "Hw" as (roots)
      "(Hstore & Hcounts & Hupper & Htable & Hfmt & Hslots & Hobjects & Hrest)".
    rewrite (big_sepM_delete bytes_cell w x (Some o) Ho).
    iDestruct "Hobjects" as "[Hobj Hobjects]".
    rewrite /bytes_cell Hx.
    iFrame "Hobj Hslots". iIntros "Hobj Hslots".
    iExists roots. iFrame "Hstore Hcounts Hupper Htable Hfmt Hslots Hrest".
    rewrite (big_sepM_delete bytes_cell w x (Some o) Ho) /bytes_cell Hx. by iFrame.
  Qed.

  Lemma known_bytes h x w err :
    bytes_receiver h x -∗ bytes_runtime w err -∗
    ⌜h = ptr x ∧ is_bytes d x = true ∧ live w x⌝.
  Proof.
    iIntros "[%Hx [-> Hfact]] Hw".
    iDestruct "Hfact" as (q o) "Hfact". iDestruct "Hw" as (roots) "[Hstore _]".
    iDestruct (object_lookup with "Hstore Hfact") as %Ho.
    iPureIntro. split; first done. split; first done. by exists o.
  Qed.

  Local Notation fields := (view_fields ptr (bytes_start ptr) bytes_auxiliary).
  Local Notation ticket := (export_ticket γ κ).

  Lemma known_owner p i w err :
    active fields ticket p i -∗ bytes_runtime w err -∗
    ⌜is_bytes d (provider i) = true ∧ live w (provider i)⌝.
  Proof.
    iIntros "[Hfields Hticket] Hw".
    iDestruct "Hfields" as "(_ & _ & _ & _ & _ & _ & _ & _ & %Hx & _)".
    iDestruct "Hw" as (roots) "[Hstore _]".
    iDestruct (exporter_live with "Hstore Hticket") as %Hlive. done.
  Qed.

  Lemma bytes_loan w err x (release : bool) (R : iProp Σ) :
    is_bytes d x = true -> live w x ->
    bytes_runtime w err -∗ R -∗
    buffer_loan (ptr x) (if release then "bf_releasebuffer" else "bf_getbuffer")
      (if release then None else Some (bytes_slot d)) (R ∗ bytes_runtime w err).
  Proof.
    iIntros (Hx Hlive) "Hw HR".
    iDestruct (open_bytes _ _ _ Hx Hlive with "Hw") as
      "((%Hn & #Hb & Hobj & Hlen) & (Htable & Hget & Hrelease) & Hclose)".
    iExists (bytes_type d), (bytes_table d).
    destruct release; simpl.
    - iSplitL "Hobj Htable Hrelease"; first by iFrame.
      iIntros "(Hobj & Htable & Hrelease)". iFrame "HR".
      iApply ("Hclose" with "[$Hb $Hobj $Hlen] [$Htable $Hget $Hrelease]"). done.
    - iSplitL "Hobj Htable Hget"; first by iFrame.
      iIntros "(Hobj & Htable & Hget)". iFrame "HR".
      iApply ("Hclose" with "[$Hb $Hobj $Hlen] [$Htable $Hget $Hrelease]"). done.
  Qed.
End Heap.
