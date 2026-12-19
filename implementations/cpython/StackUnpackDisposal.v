From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory VectorArguments PackedArguments.
From SnakeEyes.Iris Require Import LengthConversion.
From SnakeEyes.CAPI Require Import Memory Reference PointerArray.
From SnakeEyes.CPython Require Import VectorOneFrame PrependMemory VectorDictFrame BoundArguments
  KeywordArray KeywordRelease StackFreeFrame StackFreeMemory StackFreeBinding StackFreeApi.

Local Open Scope Z_scope.

Section Disposal.
  Context {W E : Type} `{Countable Id, !refinedcG Σ}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> Id -> iProp Σ.
  Variable address : Id -> loc.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable release : Id -> option E -> W -> W -> Prop.
  Variable dict : dict_symbols.

  (* Cleanup is issued just once. The loaded positional count can have
     any representation of the same integer. An invalid keyword sees
     this service immediately, before any target call. *)
  Definition su_disposal (arg : expanded_args Id) :=
    (∀ array bytes v, ⌜val_to_Z v i64 = Some (Z.of_nat (positional_count arg.2))⌝ -∗
      ⌜Z.of_nat (length (vector_values arg.2)) ≤ max_int i64⌝ -∗
      sf_loan token array 1 (address <$> vector_values arg.2) -∗
      kw_dispose runtime receiver address release dict array (address arg.1) 1 bytes arg v)%I.

  Lemma su_disposal_from_free hold e size arg :
    sf_entries dict e size -∗ free_api token MemDomain (sf_mem e) -∗
    drop_value_spec runtime hold release (sf_drop address e) -∗
    sf_names_return runtime receiver hold address arg.1
      (Z.of_nat (length (vector_keywords arg.2))) -∗
    (bc_refs receiver address (vector_values arg.2) -∗ sf_roots hold (vector_values arg.2)) -∗
    su_disposal arg.
  Proof.
    iIntros "Hentries Hmem Hdrop Hnames Hback" (array bytes v Hv Hfit) "Hloan".
    by iApply (implement_kw_dispose _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hv Hfit
      with "Hentries Hmem Hdrop Hloan Hnames Hback").
  Qed.

  (* Package only the retained values and the names tuple. The source
     dictionary can change or disappear without invalidating the loan. *)
  Lemma su_pack_array array bytes (arg : expanded_args Id) :
    live_argument receiver (address arg.1) (Some arg.1) -∗
    bc_refs receiver address (vector_values arg.2) -∗
    pp_ticket token (array offset{void*}ₗ (-1)) (length (vector_values arg.2)) -∗
    oa_scratch (array offset{void*}ₗ (-1)) bytes -∗
    pointer_array array 1 (address <$> vector_values arg.2) -∗
    kw_array receiver address array (address arg.1) 1 bytes arg ∗
      sf_loan token array 1 (address <$> vector_values arg.2).
  Proof.
    iIntros "Hnames Hvalues Hticket Hscratch Harray".
    rewrite /kw_array /sf_loan length_fmap. iFrame. by iIntros "$".
  Qed.
End Disposal.
