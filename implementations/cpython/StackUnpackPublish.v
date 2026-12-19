From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects DictWalk Memory
  VectorArguments VectorCall PackedArguments.
From SnakeEyes.CAPI Require Import Reference PointerArray.
From SnakeEyes.CPython Require Import TupleArrayFrame VectorDictFrame BoundArguments
  StackUnpackFrame StackUnpackScan StackUnpackFill StackUnpackItems StackUnpackSources
  StackUnpackDisposal StackUnpackResult.

Local Open Scope Z_scope.

Section Publish.
  Context {W Key S E : Type} `{Countable Id, !refinedcG Σ}.
  Variable m : vector_model W Id Key S E.
  Variable walk : walk_model W Id E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> Id -> iProp Σ.
  Variable address : Id -> loc.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable release : Id -> option E -> W -> W -> Prop.
  Variable dict : dict_symbols.
  Variable prepare : effect W (expanded_args Id) E.

  (* The keys become edges of the initialized names tuple. Only that
     tuple and the retained values are handed to the call or cleanup. *)
  Definition su_publish e t obj ok w scan key args (R : iProp Σ) :=
    (bc_refs receiver address (vector_keys args) -∗ runtime scan None ==∗
     pointer_array (tuple_start (address key)) 1 (address <$> vector_keys args) -∗
     ∃ mid, R ∗ live_argument receiver (address key) (Some key) ∗
       su_disposal runtime receiver address token release dict (key,args) ∗
       su_checked m walk runtime release prepare e t obj ok w mid (key,args) ∗
       runtime mid None)%I.

  Theorem su_publish_filled e t obj slot v xs kws w scan key R :
    val_to_Z v i64 = Some (Z.of_nat (length xs)) ->
    Z.of_nat (length xs + length kws) ≤ max_int i64 ->
    slot ↦|void*| -∗
    bc_refs receiver address (vector_keys (VectorArgs xs kws)) -∗
    bc_refs receiver address (vector_values (VectorArgs xs kws)) -∗
    runtime scan None -∗
    su_publish e t obj (su_valid (su_rows walk address scan kws))
      w scan key (VectorArgs xs kws) R ==∗
    su_filled token dict e t slot (address key)
      (address <$> xs) (su_rows walk address scan kws)
      (su_result m runtime receiver address release dict prepare slot v xs kws w R).
  Proof.
    iIntros (Hv Hsize) "Hslot Hkeys Hvals Hw Hpublish".
    iMod ("Hpublish" with "Hkeys Hw") as "Hpublish". iModIntro.
    iIntros (array bytes) "#Harray Hticket Hscratch Hvalues Hnames".
    destruct (su_flatten walk address scan xs kws) as [Hnames Hvalues].
    iEval (rewrite Hnames) in "Hnames". iEval (rewrite Hvalues) in "Hvalues".
    iDestruct ("Hpublish" with "Hnames") as (mid)
      "(HR & Htuple & Hdisposal & Hchecked & Hw)".
    have Hlength : length (vector_values (VectorArgs xs kws)) =
        (length xs + length kws)%nat.
    { by rewrite /vector_values /= length_app length_fmap. }
    iEval (rewrite /su_rows !length_fmap -Hlength) in "Hticket".
    iDestruct (su_pack_array receiver address token _ _ (key, VectorArgs xs kws)
      with "Htuple Hvals Hticket Hscratch Hvalues") as "[Hargs Hloan]".
    rewrite length_fmap.
    iApply (su_deliver m walk runtime receiver address token release dict prepare
      e t obj _ slot v xs kws w mid key array bytes R Hv
      with "Harray Hslot HR Hargs Hloan Hdisposal Hchecked Hw").
    by rewrite Hlength.
  Qed.
End Publish.
