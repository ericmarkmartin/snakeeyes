From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects DictWalk Memory
  VectorArguments VectorCall PackedArguments.
From SnakeEyes.CAPI Require Import DictWalk Unary Memory.
From SnakeEyes.CPython Require Import Payload MemoryGC IndexStrong TupleNewFrame
  VectorDictFrame KeywordLoad StackUnpackFrame StackUnpackGuard StackUnpackSize
  StackUnpack StackUnpackResult StackUnpackFactory.

Local Open Scope Z_scope.

Section API.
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

  Definition su_services a e :=
    (su_entries dict e ∗ fntbl_entry (su_tuple e) (tuple_new_body a) ∗
      malloc_api (aligned_ticket token) MemDomain (su_malloc e) ∗
      free_api token MemDomain (su_free e) ∗
      dict_next_spec walk runtime source live at_w (su_next e) ∗
      retain_item runtime receiver live at_w (su_retain e))%I.

  (* The same source owner is available on all exits. The caller
     supplies the out-of-memory report and the allocation protocol as
     alternatives. Only one of them runs. *)
  Theorem implement_kw_load a e t src k v xs kws w R :
    kws ≠ [] -> val_to_Z v i64 = Some (Z.of_nat (length xs)) ->
    su_services a e -∗ dict_size k (Z.of_nat (length kws)) -∗
    (dict_size k (Z.of_nat (length kws)) -∗
      WP call_ptr (su_oom e) t {{ _, R ∗ su_fail runtime prepare w }} ∧
      (⌜su_over (length xs) (length kws) = false⌝ -∗
        su_factory m walk runtime source receiver live address token release dict prepare
          a e t src k xs kws w R)) -∗
    kw_load m runtime receiver address release dict prepare t src k v xs kws w R.
  Proof.
    iIntros (Hkws Hv) "(Hfn & Htuple & Hmalloc & Hfree & Hnext & Hretain) Hdict Hprepare".
    iIntros (slot Hslot) "Hslot".
    iApply (wp_unpack_snapshot token dict e t src v k slot (length xs) (length kws)
      (su_result m runtime receiver address release dict prepare slot v xs kws w R)
      Hv with "Hfn Hdict").
    iIntros "Hdict". iSpecialize ("Hprepare" with "Hdict"). iSplit.
    - iDestruct "Hprepare" as "[Herror _]".
      iApply (wp_wand with "Herror"). iIntros (r) "[HR Hfail]".
      by iApply (su_null with "Hslot HR Hfail").
    - iDestruct "Hprepare" as "[_ Hfactory]". iIntros (Hfit).
      iFrame "Hmalloc Hfree".
      by iApply (su_allocate_from_tuple m walk runtime source receiver live address
        token release dict prepare a e t src k slot v xs kws w R Hkws Hv Hfit
        with "Htuple Hnext Hretain Hslot (Hfactory [])").
  Qed.
End API.
