From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Integer Errors Number HashInteger.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Exception Integer Errors.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCode Release ReleaseCounts
  Indicator Clear ThreadCounts ThreadClients LongFrame LongDispatch LongError LongCounts
  HashDispatch HashSlotFrame HashFallback HashCondition HashCast HashFinish
  LongHashFrame LongHashFinish LongHashClients LongHashRecovery.

Section Validation.
  Context `{Countable Id} {E : Type}.
  Local Notation heap := (object_heap Id).
  Variable outside : heap -> Id -> nat.
  Variable finalize : Id -> option E -> heap -> heap -> Prop.
  Variable errors : error_model heap Id E.
  Variable classes : conversion_error -> Id.
  Variable payload : heap -> Id -> option Z.
  Variable reject : heap -> E -> heap -> Prop.

  (* Both decrements use the same finalization relation. A cleared
     indicator drops the exception instance. The final Py_DECREF drops
     the method's return value. *)
  Definition counted_hash_validation : hash_validation heap Id E := {|
    hash_payload := payload;
    cast_failure := conversion_raise errors classes;
    clear_cast := λ e, released outside finalize (instance (exceptions errors) e) None;
    hash_type_error := reject;
    release_hash := released outside finalize
  |}.

  Definition preserves_integer :=
    forall x n w e mid after, payload w x = Some n ->
      conversion_raise errors classes SsizeOverflow w e mid ->
      released outside finalize (instance (exceptions errors) e) None mid after ->
      live after x -> payload after x = Some n.

  Lemma immutable_integer_payload :
    (forall x w after, live after x -> payload after x = payload w x) -> preserves_integer.
  Proof. intros Hstable x n w e mid after Hn _ _ Hlive. by rewrite (Hstable x w after Hlive). Qed.
End Validation.

Section Counted.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id} {E : Type}.
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Local Notation heap := (object_heap Id).
  Variable outside : heap -> Id -> nat.
  Variable finalize : Id -> option E -> heap -> heap -> Prop.
  Variable errors : error_model heap Id E.
  Variable classes : conversion_error -> Id.
  Variable payload : heap -> Id -> option Z.
  Variable reject : heap -> E -> heap -> Prop.
  Local Notation model := (counted_hash_validation outside finalize errors classes payload reject).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation receiver := (counted_receiver γ ptr).
  Local Notation exception_id := (instance (exceptions errors)).
  Local Notation class := (exception_address ptr exception_id).

  Variable tls t : loc.
  Variable env : hash_symbols.
  Variable conversion : long_symbols.
  Variable target : addr.
  Variable rest : heap -> iProp Σ.

  Definition hash_static h : iProp Σ := (integer_hash_word env target ∗ rest h)%I.
  Definition hash_conversion :=
    conversion_runtime γ ptr outside tls t errors classes payload conversion hash_static.
  Local Notation setter := (setter_runtime γ ptr outside tls t errors classes payload hash_static).
  Local Notation resources := (long_heap ptr payload (conversion_rest γ ptr errors classes conversion hash_static)).
  Local Notation state := (thread_rest γ ptr exception_id tls t resources).

  Lemma counted_static_integer_slot :
    ⊢ static_integer_slot hash_conversion env target.
  Proof.
    iIntros "!>" (w) "Hw". iDestruct "Hw" as (roots)
      "(Hstore & Hcounts & Hupper & Htls & Hpending & Hheaders & Hflags & Hcells &
        Hdata & Hvalid & Hslot & Hrest)".
    iFrame "Hslot". iIntros "Hslot". iExists roots. by iFrame.
  Qed.

  Lemma counted_retained_integer :
    preserves_integer outside finalize errors classes payload ->
    ⊢ retained_integer model hash_conversion owned.
  Proof.
    iIntros (Hstable) "!>". iIntros (r x n w why e mid after Hn Hcast He Hclear) "[_ Hroot] Hw".
    iDestruct "Hw" as (roots) "[Hstore _]".
    iDestruct (root_live with "Hstore Hroot") as %Hlive.
    have Hwhy := integer_overflow_reason _ _ Hcast. subst why.
    iPureIntro. by apply (Hstable x n w e mid after).
  Qed.

  Lemma counted_hash_indicator :
    ⊢ indicator_safe hash_conversion class.
  Proof.
    iIntros "!>" (w e) "Hw".
    iPoseProof (counted_indicator_access γ ptr outside exception_id tls t resources) as "#Haccess".
    iDestruct (indicator_bounds _ _ _ _ _ with "Haccess Hw") as "#Hb".
    iFrame "Hw". by iApply wp_if_precond_alloc.
  Qed.

  Lemma counted_drop_result dealloc check :
    fntbl_entry (hs_decref env) (impl_Py_DECREF dealloc check) -∗
    fntbl_entry check impl_snakeeyes_immortal_bit -∗
    deallocate_last γ ptr outside state finalize dealloc -∗
    drop_hash_result model hash_conversion owned env.
  Proof.
    iIntros "#Hdec #Hcheck #Hfree !>" (p x w) "Hp Hw".
    iApply (release_nonnull with "Hdec Hcheck").
    iApply (counted_release_one with "[] Hp Hw"). iIntros (roots d). by iApply "Hfree".
  Qed.

  (* The same four digit helpers serve conversion and the static
     fallback. The clear path and the final return-value decrement
     share the concrete Py_DECREF and its deallocator obligation. *)
  Theorem counted_hash_finish signed word indicator deps helper restore dealloc check :
    let hash := conversion_hash_env conversion signed word in
    long_type conversion = hash_get_type (hs_dispatch env) ->
    long_feature conversion = hs_feature env ->
    restore_decref deps = hs_decref env ->
    preserves_integer outside finalize errors classes payload ->
    fntbl_entry (hs_as_ssize env) (long_body conversion) -∗ long_entries conversion -∗
    fntbl_entry (fn_loc target) (long_hash_body hash WordViews) -∗ lh_views hash WordViews -∗
    indicator_entries tls indicator (hs_occurred env) -∗
    clear_entries indicator deps (hs_clear env) helper restore dealloc check -∗
    deallocate_last γ ptr outside state finalize dealloc -∗
    set_string_spec errors setter receiver (long_set_string conversion) -∗
    bad_hash_report model hash_conversion env -∗
    finish_entries domain64 model hash_conversion owned class env.
  Proof.
    iIntros (hash Htype Hfeature Hdec Hstable) "Hsize #Hentries Hhash Hviews
      Hprobe #Hclear #Hfree Hsetter Hbad".
    iPoseProof (wp_owned_PyLong_AsSsize_t γ ptr outside tls t errors classes payload conversion
      hash_static _ with "Hsize Hentries Hsetter") as "#Hconvert".
    iPoseProof (long_hash_shared_code conversion signed word target
      with "Hentries Hhash Hviews") as "#Hcode".
    iPoseProof (owned_long_access γ ptr outside exception_id tls t payload
      (conversion_rest γ ptr errors classes conversion hash_static)) as "#Haccess".
    iDestruct (wp_counted_indicator γ ptr outside exception_id tls t resources
      with "Hprobe") as "[#Hthread #Hoccurred]".
    iPoseProof (wp_counted_clear γ ptr outside exception_id tls t resources finalize
      indicator deps _ _ _ _ _ with "Hthread Hclear Hfree") as "#Hreset".
    iDestruct (long_hash_conversion model hash_conversion owned env class hash target
      with "Hcode Haccess [] [] Hconvert Hoccurred [] Hreset") as "[#Hresult #Hcast]".
    { by iApply counted_retained_integer. }
    { iApply counted_static_integer_slot. }
    { iApply counted_hash_indicator. }
    iPoseProof "Hentries" as "(#Htype & #Hfeature & _)".
    iPoseProof "Hclear" as "(_ & _ & _ & _ & _ & #Hdec & #Hcheck)".
    iEval (rewrite Htype) in "Htype". iEval (rewrite Hfeature) in "Hfeature".
    iEval (rewrite Hdec) in "Hdec".
    iPoseProof (counted_drop_result with "Hdec Hcheck Hfree") as "#Hdrop".
    iFrame "Hresult Hdrop Hbad Hcast". by iFrame "Htype Hfeature".
  Qed.
End Counted.
