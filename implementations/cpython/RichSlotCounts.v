From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects MethodComparison.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Exception Reference.
From SnakeEyes.CPython Require Import Increment ConstantCounts ReferenceCounts ReleaseCounts
  ExceptionCode Thread Clear ThreadCounts ThreadClients RichSlotFrame RichSlotLookup RichSlot.

Section Counts.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id} {E : Type}.
  Local Notation heap := (object_heap Id).
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : heap -> Id -> nat.
  Variable state : heap -> option E -> iProp Σ.
  Variable protocol : comparison_protocol heap Id E.
  Variable env : rich_slot_symbols.
  Local Notation owned := (counted_owned γ ptr).
  Local Notation runtime := (release_runtime γ ptr outside state).
  Local Notation declined := (declined_object protocol).

  Definition rs_immortal : iProp Σ :=
    (□ ∀ h, state h None -∗ ⌜live h declined⌝ ∗ low_count (ptr declined) (max_int u32) ∗
      (low_count (ptr declined) (max_int u32) -∗ state h None))%I.

  Lemma counted_rs_decline :
    rs_declined env = ptr declined ->
    rs_immortal -∗ rs_decline protocol runtime owned env.
  Proof.
    iIntros (Haddr) "#Hsat !>". iIntros (h) "Hw". rewrite Haddr.
    iDestruct "Hw" as (roots) "(Hstore & Hcounts & Hupper & Hstate)".
    iDestruct ("Hsat" with "Hstate") as "(%Hlive & Hword & Hclose)".
    iPoseProof (retain_live γ ptr outside (λ _ _, emp%I) h declined (None : option E)
      Hlive with "[Hstore Hcounts]") as "Hcount".
    { iExists roots. by iFrame. }
    iMod (saturated_retain with "Hword Hcount") as "[Hword [Href Hw]]".
    iDestruct "Hw" as (more) "(Hstore & Hcounts & _)".
    iAssert (⌜(ptr declined).2 ≠ 0⌝)%I as %Hnz.
    { iDestruct "Hword" as "(#Hbounds & _)".
      iDestruct (loc_in_bounds_ptr_in_range with "Hbounds") as %[Hmin _].
      rewrite /min_alloc_start in Hmin. iPureIntro. lia. }
    iModIntro. iSplitL "Href".
    { iExists (ptr declined). iFrame. by rewrite val_to_of_loc. }
    iExists more. iFrame. by iApply "Hclose".
  Qed.
End Counts.

Section Thread.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id} {E : Type}.
  Local Notation heap := (object_heap Id).
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : heap -> Id -> nat.
  Variable instance : E -> Id.
  Variable tls t : loc.
  Variable rest : heap -> iProp Σ.
  Variable finalize : Id -> option E -> heap -> heap -> Prop.
  Variable protocol : comparison_protocol heap Id E.
  Variable env : rich_slot_symbols.
  Local Notation owned := (counted_owned γ ptr).
  Local Notation runtime := (thread_runtime γ ptr outside instance tls t rest).
  Local Notation state := (thread_rest γ ptr instance tls t rest).

  (* Clearing a lookup exception really runs PyErr_Clear, including
     nullable decref and any resulting deallocation on this thread. *)
  Lemma counted_rs_clear indicator deps helper restore dealloc check :
    rs_get env = indicator_get_thread indicator ->
    rs_declined env = ptr (declined_object protocol) ->
    clear_lookup_error protocol = (λ e, released outside finalize (instance e) None) ->
    fntbl_entry (rs_get env) (impl__PyThreadState_GET tls) -∗
    clear_entries indicator deps (rs_clear env) helper restore dealloc check -∗
    deallocate_last γ ptr outside state finalize dealloc -∗
    rs_immortal ptr state protocol -∗
    thread_get runtime (rs_get env) t ∗ rs_clear_support protocol runtime owned env.
  Proof.
    iIntros (Hget Haddr Hrelease) "#Hfn Hcode Hfree Hsat".
    iPoseProof (counted_thread_access γ ptr outside instance tls t rest) as "#Haccess".
    iPoseProof (wp__PyThreadState_GET with "Hfn Haccess") as "#Hthread".
    iFrame "Hthread". rewrite /rs_clear_support Hrelease. iSplitL "Hcode Hfree".
    - iApply (wp_counted_clear with "[] Hcode Hfree"). by rewrite -Hget.
    - by iApply (counted_rs_decline _ _ _ _ _ _ Haddr with "Hsat").
  Qed.
End Thread.
