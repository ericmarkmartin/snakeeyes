From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects DictWalk Memory
  VectorArguments VectorCall PackedArguments.
From SnakeEyes.CAPI Require Import DictWalk Ssize PointerArray.
From SnakeEyes.CPython Require Import IndexStrong TuplePutCode TupleNewFrame VectorDictFrame StackUnpackFrame
  StackUnpackSize StackUnpackScan StackUnpack StackUnpackItems StackUnpackSources
  StackUnpackResult StackUnpackPublish.

Local Open Scope Z_scope.

Section Loans.
  Context {W Key S E : Type} `{Countable Id, !refinedcG Σ}.
  Variable m : vector_model W Id Key S E.
  Variable walk : walk_model W Id E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable source receiver : loc -> Id -> iProp Σ.
  Variable live : W -> Id -> Prop.
  Variable address : Id -> loc.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable release : Id -> option E -> W -> W -> Prop.
  Variable dict : dict_symbols.
  Variable prepare : effect W (expanded_args Id) E.
  Local Notation at_w := (λ _ : W, address).

  (* These loans are required after any effects of creating and tracking
     the fresh tuple. The cells and live-entry order describe that world. *)
  Definition su_readable e t src k names xs kws w R :=
    (∃ key scan obj sparse q,
       ⌜names = address key ∧ positions walk scan obj = Some sparse ∧
         live_entries sparse = kws ∧ Z.of_nat (length sparse) ≤ max_int ssize_t ∧
         Forall (λ x, live scan x ∧ (address x).2 ≠ 0) xs⌝ ∗
       su_key_loans walk runtime address scan kws ∗
       pointer_array src q (address <$> xs) ∗ source k obj ∗ runtime scan None ∗
       (pointer_array src q (address <$> xs) -∗ source k obj -∗
        su_publish m walk runtime receiver address token release dict prepare e t obj
          (valid_keywords walk scan obj) w scan key (VectorArgs xs kws) R))%I.

  Lemma su_snapshot_from_loans e t src k slot names v xs kws w R :
    val_to_Z v i64 = Some (Z.of_nat (length xs)) ->
    su_over (length xs) (length kws) = false ->
    dict_next_spec walk runtime source live at_w (su_next e) -∗
    retain_item runtime receiver live at_w (su_retain e) -∗
    slot ↦|void*| -∗ loc_in_bounds names (ly_size struct_tupleobject) -∗
    tuple_cleared names (Z.of_nat (length kws)) -∗
    su_readable e t src k names xs kws w R -∗
    su_snapshot token dict e t src k slot (length xs) (length kws)
      (su_result m runtime receiver address release dict prepare slot v xs kws w R)
      (val_of_loc names).
  Proof.
    iIntros (Hv Hfit) "#Hnext #Hretain Hslot Hbound Htuple Hloans".
    iDestruct "Hloans" as (key scan obj sparse q (-> & Hs & Hkws & Hsize & Hxs))
      "(Hloans & Hsrc & Hk & Hw & Hpublish)".
    iRight. iExists (address key), (address <$> xs), (su_rows walk address scan kws).
    iFrame "Hbound Htuple". iSplit; first by rewrite /su_rows !length_fmap.
    iApply (su_sources walk runtime source receiver live address token dict e t src k slot
      (address key) q xs kws scan obj sparse _ Hs Hkws Hsize Hxs
      with "Hnext Hretain Hloans Hsrc Hk Hw").
    iIntros "Hsrc Hk Hkeys Hvals Hw".
    iApply (su_publish_filled m walk runtime receiver address token release dict prepare
      e t obj slot v xs kws w scan key R Hv with "Hslot Hkeys Hvals Hw [Hsrc Hk Hpublish]").
    - apply su_extent in Hfit. rewrite /su_bytes in Hfit. lia.
    - have Hvalid := su_rows_valid walk address scan obj sparse Hs.
      rewrite Hkws in Hvalid. rewrite Hvalid. by iApply ("Hpublish" with "Hsrc Hk").
  Qed.
End Loans.
