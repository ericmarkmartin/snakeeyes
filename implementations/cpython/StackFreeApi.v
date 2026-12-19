From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory VectorArguments PackedArguments.
From SnakeEyes.Iris Require Import LengthConversion ReleaseAll.
From SnakeEyes.CAPI Require Import Memory Reference PointerArray VectorArray.
From SnakeEyes.CPython Require Import Payload TypeCode TypeOps VectorDictFrame BoundArguments
  KeywordArray KeywordRelease StackFreeFrame StackFreeLoop StackFree StackFreeMemory StackFreeBinding.

Local Open Scope Z_scope.

Section API.
  Context {W E : Type} `{Countable Id, !refinedcG Σ}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> Id -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable address : Id -> loc.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable release : Id -> option E -> W -> W -> Prop.

  Definition sf_entries dict e size :=
    (fntbl_entry (vk_free dict) (sf_body e) ∗ fntbl_entry (sf_tail e) (sf_last e) ∗
      fntbl_entry (sf_size e) (impl_PyTuple_GET_SIZE size) ∗ fntbl_entry size impl_Py_SIZE)%I.

  Definition sf_roots xs := ([∗ list] x ∈ xs, hold x)%I.

  (* A caller loan and its return permission recover each temporary
     owner separately. Reading the immutable names tuple takes place
     after the callback, when the source dict may already be empty. *)
  Definition sf_names_return key n :=
    (∀ last err, live_argument receiver (address key) (Some key) -∗ runtime last err -∗
      var_size (address key) n ∗
      (var_size (address key) n -∗ hold key ∗ runtime last err))%I.

  Lemma implement_kw_dispose dict e size array q bytes (arg : expanded_args Id) v :
    val_to_Z v i64 = Some (Z.of_nat (positional_count arg.2)) ->
    Z.of_nat (length (vector_values arg.2)) ≤ max_int i64 ->
    sf_entries dict e size -∗ free_api token MemDomain (sf_mem e) -∗
    drop_value_spec runtime hold release (sf_drop address e) -∗
    sf_loan token array q (address <$> vector_values arg.2) -∗
    sf_names_return arg.1 (Z.of_nat (length (vector_keywords arg.2))) -∗
    (bc_refs receiver address (vector_values arg.2) -∗ sf_roots (vector_values arg.2)) -∗
    kw_dispose runtime receiver address release dict array (address arg.1) q bytes arg v.
  Proof.
    iIntros (Hv Hfit) "(Hfn & Htail & Hsize & Hread) Hmem Hdrop Hloan Hkey Hback".
    iIntros (last err) "(Hnames & Hvalues & Hword & Hxs) Hw".
    iApply (wp__PyStack_UnpackDict_Free _ _ _ _ _ _
      (Z.of_nat (length (vector_keywords arg.2))) _ (address <$> vector_values arg.2) _
      Hv with "Hfn Hxs").
    - rewrite /vector_values /positional_count length_fmap length_app length_fmap. lia.
    - by rewrite length_fmap.
    - iDestruct ("Hkey" with "Hnames Hw") as "[Hsize_cell Hreturn]".
      iPoseProof (read_PyTuple_GET_SIZE _ _ (address arg.1)
        (Z.of_nat (length (vector_keywords arg.2))) with "Hread Hsize") as "#Hcount".
      iApply ("Hcount" with "Hsize_cell"). iIntros (ret Hret) "Hsize_cell". iSplit; first done.
      iDestruct ("Hreturn" with "Hsize_cell") as "[Hname Hw]".
      iPoseProof ("Hback" with "Hvalues") as "Hroots".
      iApply (sf_drain with "Htail Hmem Hword Hloan").
      iApply (run_release_all runtime hold release _ (expanded_refs arg) err last
        with "Hdrop [Hname Hroots] Hw").
      rewrite /expanded_refs big_sepL_app big_sepL_singleton. by iFrame.
  Qed.
End API.
