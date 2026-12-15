From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects BufferExports BufferAccess.
From SnakeEyes.Iris Require Import Contract Ownership BufferExports BufferAccess.
From SnakeEyes.CAPI Require Import BufferAccess.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCode Release ReleaseCounts
  BufferCode BufferStorage BufferRegistration BufferRelease BufferFillOwner BufferInstall BytesHeap.

Section Owner.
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
  Variable x : Id.

  (* Stash the caller's existing root in the runtime while the
     temporary export is active. It can never be the last root. *)
  Definition keep_owner w err : iProp Σ := (root γ x ∗ rest w err)%I.
  Definition owner_runtime := bytes_runtime (T:=T) d γ κ ptr outside keep_owner fmt.

  Definition owner_ticket (t : T) (v : export_view Id Id) : iProp Σ :=
    (⌜exporter v = x⌝ ∗ export_ticket γ κ t v)%I.

  Definition owner_reference h y : iProp Σ :=
    (⌜y = x⌝ ∗ counted_owned γ ptr h y)%I.

  Local Notation auxiliary := (bytes_auxiliary (T:=T) d).
  Local Notation start := (bytes_start ptr).
  Local Notation locate := (λ _ : unit, bytes_slot d).
  Local Notation payload := (format_runtime (bytes_state d ptr keep_owner) fmt).
  Local Notation capsule := (registered_state (T:=T) (B:=Id) κ payload).

  Lemma keep_reference w err :
    root γ x ∗ bytes_runtime (T:=T) d γ κ ptr outside rest fmt w err ⊣⊢ owner_runtime w err.
  Proof.
    iSplit.
    - iIntros "[Hroot Hw]". iDestruct "Hw" as (roots)
        "(Hstore & Hcounts & Hupper & Htable & Hfmt & Hslots & Hobjects & Hrest)".
      iExists roots. by iFrame.
    - iIntros "Hw". iDestruct "Hw" as (roots)
        "(Hstore & Hcounts & Hupper & Htable & Hfmt & Hslots & Hobjects & Hroot & Hrest)".
      iFrame "Hroot". iExists roots. by iFrame.
  Qed.

  (* The client proves that no error or finalizer branch is taken.
     Its proof needs no assumptions about the error helpers' effects. *)
  Definition owner_model : access_model (object_heap Id) Id Id unit T E :=
    bytes_model d (λ _ _ _ _, True) (released outside (λ _ _ _ _, False)).

  Lemma release_owner_root dec check dealloc :
    fntbl_entry dec (impl_Py_DECREF dealloc check) -∗
    fntbl_entry check impl_snakeeyes_immortal_bit -∗
    drop_owner owner_model owner_runtime owner_reference dec.
  Proof.
    iIntros "#Hdec #Hcheck !>" (h y w err _) "[-> Howner] Hw".
    iApply (release_nonnull with "Hdec Hcheck").
    iApply (counted_release_one γ ptr outside capsule (λ _ _ _ _, False)
      dealloc h x w err with "[] Howner Hw").
    iIntros (roots o _ Hnone _) "Hstore _ Hrest _".
    iDestruct "Hrest" as "(_ & _ & _ & _ & Hroot & _)".
    iDestruct (root_present with "Hstore Hroot") as %Hin. contradiction.
  Qed.

  Lemma owner_methods :
    ⊢ release_methods owner_model owner_runtime ptr start auxiliary owner_ticket locate.
  Proof.
    iIntros "!>" (p i w err) "[Hfields [%Hx Hticket]] Hw".
    iDestruct (known_owner d γ κ ptr outside keep_owner fmt p i w err
      with "[$Hfields $Hticket] Hw") as %[Hbytes Hlive].
    iApply (bytes_loan _ _ _ _ _ _ _ _ _ _ true
      (active (view_fields ptr start auxiliary) owner_ticket p i) Hbytes Hlive
      with "Hw [$Hfields $Hticket]"). done.
  Qed.

  Lemma retire_owner :
    ⊢ retire_without_hook owner_model owner_runtime owner_reference ptr auxiliary owner_ticket.
  Proof.
    iIntros "!>" (p i w err Hnone) "Haux [%Hx Hticket] Hw".
    iPoseProof (registered_retirement γ κ ptr outside payload owner_model auxiliary
      with "[]") as "#Hretire".
    { iIntros "!>" (q j) "[_ Htail]". by iApply (installed_suffix with "Htail"). }
    iMod ("Hretire" $! p i w err with "[//] Haux Hticket Hw") as "(Htail & Howner & Hw)".
    iModIntro. by iFrame.
  Qed.

  Theorem wp_bytes_owner_release api dec ty check dealloc :
    fntbl_entry api (impl_PyBuffer_Release dec ty) -∗
    fntbl_entry ty BufferCode.impl_Py_TYPE -∗
    fntbl_entry dec (impl_Py_DECREF dealloc check) -∗
    fntbl_entry check impl_snakeeyes_immortal_bit -∗
    release_api owner_model owner_runtime ptr start auxiliary owner_ticket api.
  Proof.
    iIntros "Hapi Htype Hdec Hcheck".
    iApply (wp_PyBuffer_Release _ _ owner_reference _ _ _ _ locate with "Hapi").
    iFrame "Htype". iSplitR; first iApply owner_methods.
    iSplitR; first iApply retire_owner. iSplitR.
    - iIntros "!>" (p i k w err Hrelease). discriminate.
    - by iApply (release_owner_root with "Hdec Hcheck").
  Qed.
End Owner.
