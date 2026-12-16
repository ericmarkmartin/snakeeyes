From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Construction SequenceStorage SequenceProducts.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Reference.
From SnakeEyes.CPython Require Import SequenceCheck ListRuntime ListRuntimeAddresses GCTrackFrame NoMemoryGuard
  ReserveState ReserveHeap TupleCollectModel TupleCommit TupleSupply TupleRecycle TupleReserve
  TupleCacheExact TupleCreate TuplePrivate TupleConstructionClients.
From SnakeEyes.Examples.Construction Require Import Code.

Local Open Scope Z_scope.

Section Cached.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable effects : sequence_effects Id loc.
  Variable env : oom_env.
  Variable track : track_env.
  Variable d : reserve_env.
  Variable t interp error_class mt : loc.
  Local Notation heap := (reserve_heap env track d t interp error_class mt).
  Local Notation runtime := (λ addr, list_runtime token γ η addr outside resident heap).
  Local Notation receiver := (list_handle γ ptr resident).
  Local Notation row := (tuple_row γ η ptr effects).
  Local Notation cls := (family_class effects TuplePayload).
  Local Notation hit := (cache_hit track d interp ptr outside effects).
  Local Notation alt := (cache_addresses ptr).
  Local Notation strict := (cached_effects effects).
  Implicit Types (w : sequence_world Id) (x y : Id).

  Lemma builder_supply cache e a w n x :
    hit cache e a w n x -∗ ⌜0 < n ∧ ptr cls = alt w x cls⌝ ∗
      tuple_supply (alt w x) outside heap strict e a w n.
  Proof.
    iIntros "Hcache". iAssert (⌜0 < n ∧ ptr cls = alt w x cls⌝)%I as %[Hpos Hclass].
    { iDestruct "Hcache" as (next k helper (_ & Hrange & _ & [_ Hclass] & _)) "_".
      iPureIntro. split; first lia. by apply cache_existing, live_class. }
    iSplit; first done.
    iPoseProof (cache_context ptr outside effects track d interp cache e a w n x with "Hcache")
      as "Hcache".
    iApply (tuple_supply_from_cache _ _ _ _ _ _ _ _ Hpos).
    by iApply (tuple_cache_reserved with "Hcache").
  Qed.

  (* The real pop routine overwrites the old bucket head's count and
     consumes the link in slot zero. PyTuple_New then nulls every cell. *)
  Theorem wp_client_tuple_new_cache client cache e a api w iv n x :
    val_to_Z iv i64 = Some n ->
    fntbl_entry client (impl_client_tuple_new api) -∗ tuple_new_entries e a api -∗
    hit cache e a w n x -∗ runtime ptr w None -∗
    WP Call (Val client) [Val iv] {{ v,
      ⌜v = val_of_loc (ptr x) ∧ new_tuple_at effects w x ∧ ¬ resident x⌝ ∗
      private_tuple γ ptr outside effects x (vacant n) ∗ runtime ptr w None }}.
  Proof.
    iIntros (Hi) "Hfn Hapi Hcache Hw".
    iAssert (⌜residents_live resident w⌝)%I as %Hr.
    { by iDestruct "Hw" as "(%roots & %pool & $ & _)". }
    iDestruct (builder_supply with "Hcache") as "[%Hfacts Hsupply]".
    destruct Hfacts as [Hpos Hcls]. have Hagree := cache_existing ptr w x.
    iPoseProof (list_runtime_readdress _ _ _ _ _ _ _ _ _ _ Hagree with "Hw") as "Hw".
    iPoseProof (wp_client_tuple_new token γ η (alt w x) outside resident heap strict
      client e a api w iv n Hi Hpos with "Hfn Hapi Hsupply Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "[[_ (%err & %Hfalse & _)]|Hok]"; first contradiction.
    iDestruct "Hok" as (y [-> Hy]) "[Hb Hw]".
    iAssert (⌜y = x ∧ ¬ resident x⌝)%I as %[-> Hnr].
    { iDestruct "Hb" as "(_ & Hb & _)". by iApply (cache_identity ptr resident effects w x y Hr Hy with "Hb"). }
    rewrite cache_address. iSplit; first done.
    iSplitR "Hw".
    - iEval (rewrite /private_tuple tuple_slots_vacant cache_address) in "Hb".
      rewrite /private_tuple tuple_slots_vacant Hcls. done.
    - iApply (list_runtime_readdress with "Hw"). intros z Hz. by symmetry; apply Hagree.
  Qed.

  Theorem wp_client_tuple_one_cache client cache e a s make set retain y flags w x :
    feature flags (1 ≪ 26) = true ->
    singleton_entries client e a s make set retain -∗ hit cache e a w 1 x -∗
    type_flags (ptr cls) flags -∗ live_argument receiver (ptr y) (Some y) -∗ runtime ptr w None -∗
    WP call_ptr client (ptr y) {{ v,
      ⌜v = val_of_loc (ptr x) ∧ new_tuple_at effects w x ∧ ¬ resident x⌝ ∗
      type_flags (ptr cls) flags ∗ live_argument receiver (ptr y) (Some y) ∗
      row x [y] ∗ root γ x ∗ runtime ptr (copied effects w TuplePayload x [y]) None }}.
  Proof.
    iIntros (Hflag) "Hentries Hcache Hflags Hy Hw".
    iAssert (⌜residents_live resident w ∧ live (sequence_heap w) y⌝)%I as %[Hr Hlive].
    { iDestruct "Hw" as (roots pool Hr) "[Hseq _]". iDestruct "Hy" as "[_ Hy]".
      iDestruct (list_handle_live _ _ _ _ _ _ _ _ Hr with "Hseq Hy") as %[_ Hlive]. done. }
    iDestruct (builder_supply with "Hcache") as "[%Hfacts Hsupply]".
    destruct Hfacts as [_ Hcls]. have Hagree := cache_existing ptr w x.
    have Hsame := Hagree y Hlive.
    iPoseProof (list_runtime_readdress _ _ _ _ _ _ _ _ _ _ Hagree with "Hw") as "Hw".
    iPoseProof (wp_client_tuple_one token γ η (alt w x) outside resident heap strict
      client e a s make set retain y flags w Hflag with "Hentries Hsupply [Hflags] [Hy] Hw") as "Hrun".
    { by rewrite Hcls. }
    { by rewrite /live_argument /list_handle Hsame. }
    iEval (rewrite -Hsame) in "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "(Hflags & Hy & Hout)".
    iDestruct (cache_published token γ η ptr outside resident effects env track d t interp
      error_class mt w x [y] v Hr with "Hout") as "[$ Hout]".
    iFrame "Hout". rewrite Hcls /live_argument /list_handle Hsame. by iFrame.
  Qed.
End Cached.
