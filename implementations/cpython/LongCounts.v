From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Integer Errors.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import CString Integer Errors.
From SnakeEyes.CPython Require Import Headers ReferenceCounts Thread ThreadCounts Probe SequenceCheck
  LongValue LongFields LongFrame LongDispatch LongError.

Section LongHeap.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id}.
  Context {E : Type}.
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable exception_id : E -> Id.
  Variable tls t : loc.
  Local Notation heap := (object_heap Id).
  Local Notation receiver := (counted_receiver γ ptr).

  Variable payload : heap -> Id -> option Z.
  Variable rest : heap -> iProp Σ.

  (* Every class supplies its flag word once for all instances. A
     receiver can itself be a class and can even be its own type. *)
  Definition long_flag_cell h x (entry : option (object_record Id)) : iProp Σ :=
    match entry with
    | Some d =>
        match kind d with
        | ClassBases _ => ∃ flags, type_flags (ptr x) flags ∗
            ⌜∀ y obj, object_at h y obj -> class_id obj = x ->
              feature flags (1 ≪ 24) = present (payload h y)⌝
        | _ => emp
        end
    | None => emp
    end%I.

  Definition long_object_cell h x (entry : option (object_record Id)) : iProp Σ :=
    match entry, payload h x with
    | Some _, Some n => ∃ tag ds, ⌜long_encoding tag ds n⌝ ∗ long_cells (ptr x) tag ds
    | _, _ => emp
    end%I.

  Definition long_heap h : iProp Σ :=
    (([∗ map] x ↦ entry ∈ h, long_flag_cell h x entry) ∗
     ([∗ map] x ↦ entry ∈ h, long_object_cell h x entry) ∗ rest h)%I.

  Definition long_thread :=
    thread_runtime γ ptr outside exception_id tls t long_heap.

  (* An owned result can be inspected via its root alone. No lock on
     the object's abstract record is needed across error cleanup. *)
  Lemma live_long_access (argument : loc -> Id -> iProp Σ) :
    (□ ∀ p x h roots, object_store γ h roots -∗ argument p x -∗
      ⌜p = ptr x /\ live h x⌝) -∗ long_access payload long_thread argument.
  Proof.
    iIntros "#Hlive !>" (p x h). iSplit.
    - iIntros "!> [Hargument Hw]".
      iDestruct "Hw" as (roots)
        "(Hstore & Hcounts & Hupper & Htls & Hpending & Hheaders & Hflags & Hrest)".
      iDestruct ("Hlive" with "Hstore Hargument") as %[-> [d Hx]].
      iDestruct (store_closed with "Hstore") as %Hclosed.
      destruct (class_of_live _ _ _ Hclosed Hx) as (cls & bases & Hcls & Hkind).
      iDestruct (big_sepM_lookup_acc (class_cell ptr) h x (Some d) Hx with "Hheaders")
        as "[Htype Hclose]".
      iDestruct (big_sepM_lookup_acc (long_flag_cell h) h (class_id d) (Some cls) Hcls with "Hflags")
        as "[Hflag Hrestore]".
      rewrite /long_flag_cell Hkind.
      iDestruct "Hflag" as (flags) "[Hflag %Hfeature]".
      iExists (ptr (class_id d)), flags. iSplit; first by iPureIntro; apply (Hfeature x d).
      iFrame "Htype Hflag". iIntros "Htype Hflag". iFrame "Hargument".
      iExists roots. iFrame "Hstore Hcounts Hupper Htls Hpending Hrest".
      iSplitL "Hclose Htype"; first by iApply "Hclose".
      iApply "Hrestore". iExists flags. by iFrame.
    - destruct (payload h x) as [n|] eqn:Hpayload; last done.
      iIntros "!> [Hargument Hw]".
      iDestruct "Hw" as (roots)
        "(Hstore & Hcounts & Hupper & Htls & Hpending & Hheaders & Hflags & Hcells & Hrest)".
      iDestruct ("Hlive" with "Hstore Hargument") as %[-> [d Hx]].
      iDestruct (big_sepM_lookup_acc (long_object_cell h) h x (Some d) Hx with "Hcells")
        as "[Hcell Hclose]".
      rewrite /long_object_cell Hpayload.
      iDestruct "Hcell" as (tag ds Henc) "Hcell". iExists tag, ds. iSplit; first done.
      iFrame "Hcell". iIntros "Hcell". iFrame "Hargument".
      iExists roots. iFrame "Hstore Hcounts Hupper Htls Hpending Hheaders Hflags Hrest".
      iApply "Hclose". iExists tag, ds. by iFrame.
  Qed.

  Lemma counted_long_access : ⊢ long_access payload long_thread receiver.
  Proof.
    iApply live_long_access. iIntros "!>" (p x h roots) "Hstore [-> Hfact]".
    iDestruct "Hfact" as (q d) "Hfact".
    iDestruct (object_lookup with "Hstore Hfact") as %Hx. iPureIntro. split; first done.
    by exists d.
  Qed.

  Lemma owned_long_access : ⊢ long_access payload long_thread (counted_owned γ ptr).
  Proof.
    iApply live_long_access. iIntros "!>" (p x h roots) "Hstore [-> Hroot]".
    iDestruct (root_live with "Hstore Hroot") as %Hx. done.
  Qed.
End LongHeap.

Section Diagnostics.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id}.
  Context {E : Type}.
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable tls t : loc.
  Local Notation heap := (object_heap Id).
  Local Notation receiver := (counted_receiver γ ptr).

  Variable model : error_model heap Id E.
  Variable classes : conversion_error -> Id.
  Variable payload : heap -> Id -> option Z.
  Variable env : long_symbols.
  Variable rest : heap -> iProp Σ.
  Local Notation exception_id := (instance (exceptions model)).

  Definition long_diagnostic why : iProp Σ :=
    (thread_cell (conversion_cell env why) (ptr (classes why)) ∗
     receiver (ptr (classes why)) (classes why) ∗
     cstring (conversion_literal env why) (conversion_message why))%I.

  Definition long_diagnostics : iProp Σ :=
    (long_diagnostic IntegerRequired ∗ long_diagnostic SsizeOverflow)%I.

  Lemma open_diagnostic why :
    long_diagnostics -∗ long_diagnostic why ∗ (long_diagnostic why -∗ long_diagnostics).
  Proof.
    iIntros "[Htype Hoverflow]". destruct why.
    - iFrame "Htype". iIntros "Htype". by iFrame.
    - iFrame "Hoverflow". iIntros "Hoverflow". by iFrame.
  Qed.

  Definition conversion_inner h : iProp Σ :=
    (⌜∀ why, class_valid (exceptions model) h (classes why)⌝ ∗ rest h)%I.

  Definition conversion_rest h : iProp Σ := (long_diagnostics ∗ conversion_inner h)%I.
  Definition conversion_runtime :=
    long_thread γ ptr outside exception_id tls t payload conversion_rest.
  Definition setter_runtime :=
    long_thread γ ptr outside exception_id tls t payload conversion_inner.

  Lemma counted_long_globals :
    ⊢ long_globals model classes conversion_runtime setter_runtime receiver env.
  Proof.
    iIntros "!>" (why h) "Hw".
    iDestruct "Hw" as (roots)
      "(Hstore & Hcounts & Hupper & Htls & Hpending & Hheaders & Hflags & Hcells & Hdata & %Hvalid & Hrest)".
    iDestruct (open_diagnostic why with "Hdata") as "[([%Hlayout Hcell] & Hp & Hbytes) Hclose]".
    iDestruct "Hcell" as (q) "Hcell".
    iExists q, (ptr (classes why)). iSplit; first by iPureIntro; split; [done|apply Hvalid].
    iFrame "Hcell Hp Hbytes". iSplitL "Hstore Hcounts Hupper Htls Hpending Hheaders Hflags Hcells Hrest".
    - iExists roots. by iFrame.
    - iIntros (e after) "Hcell Hp Hbytes Hw".
      iDestruct "Hw" as (roots')
        "(Hstore & Hcounts & Hupper & Htls & Hpending & Hheaders & Hflags & Hcells & Hrest)".
      iExists roots'. iFrame "Hstore Hcounts Hupper Htls Hpending Hheaders Hflags Hcells Hrest".
      iApply "Hclose". iFrame "Hp Hbytes". iSplit; first done. by iExists q.
  Qed.

  Lemma wp_counted_PyLong_AsSsize_t api :
    fntbl_entry api (long_body env) -∗ long_entries env -∗
    set_string_spec model setter_runtime receiver (long_set_string env) -∗
    as_ssize_spec payload (conversion_raise model classes) conversion_runtime receiver api.
  Proof.
    iIntros "Hapi Hentries Hsetter".
    iApply (wp_PyLong_AsSsize_t with "Hapi Hentries [] [] Hsetter").
    - iApply counted_long_access.
    - iApply counted_long_globals.
  Qed.

  Lemma wp_owned_PyLong_AsSsize_t api :
    fntbl_entry api (long_body env) -∗ long_entries env -∗
    set_string_spec model setter_runtime receiver (long_set_string env) -∗
    as_ssize_spec payload (conversion_raise model classes) conversion_runtime (counted_owned γ ptr) api.
  Proof.
    iIntros "Hapi Hentries Hsetter".
    iApply (wp_PyLong_AsSsize_t_for with "Hapi Hentries [] [] Hsetter").
    - iApply owned_long_access.
    - iApply counted_long_globals.
  Qed.
End Diagnostics.
