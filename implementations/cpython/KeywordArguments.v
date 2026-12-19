From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Calls VectorArguments VectorCall.
From SnakeEyes.CAPI Require Import Reference.
From SnakeEyes.CPython Require Import Payload CheckCall VectorBridge PrependCopy
  MakeTpCallFrame VectorDictFrame BoundVector BoundArguments BoundCallbacks
  DictCountCode KeywordDispatch KeywordExpand.

Local Open Scope Z_scope.

Section Contents.
  Context {W Key S E : Type} `{Countable Id, !refinedcG Σ}.
  Variable m : vector_model W Id Key S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable address : Id -> loc.
  Variable resolve : W -> Id -> option addr.
  Variable dict : dict_symbols.
  Variable t : loc.

  Definition packed_response p a k f args keywords w ret :=
    (receiver p f ∗ receiver a args ∗ live_argument receiver k keywords ∗
      object_post runtime owned (apply_call (calls m) f (Some args) keywords w) ret)%I.

  (* The pending-free world provides the argument storage. A present
     dictionary lends its count just long enough to choose the path.
     All source elements, including repeated identities, keep their order. *)
  Definition kw_inputs fn p a k f args keywords w :=
    match keywords with
    | None => bc_unpack m runtime receiver address a f args w
    | Some kw =>
        (receiver a args -∗ receiver k kw -∗ runtime w None -∗
         ∃ q xs kws, pp_tuple a q (address <$> xs) ∗ dict_size k (length kws) ∗
           (dict_size k (length kws) -∗
            if bool_decide (Z.of_nat (length kws) = 0)
            then kw_empty m runtime receiver address a k f args kw q xs w
            else kw_expand m runtime receiver owned address dict t fn p a k f args kw q xs kws w))%I
    end.

  Definition kw_provider :=
    (□ ∀ fn p a k f args keywords w,
       ⌜resolve w f = Some fn⌝ -∗ ⌜tuple_args (calls m) w args⌝ -∗
       ⌜optional_input (dict_args (calls m) w) keywords⌝ -∗
       kw_inputs fn p a k f args keywords w)%I.

  Lemma wp_vector_packed mt api size fn p a k f args keywords w :
    dispatch (calls m) w f = VectorCall -> resolve w f = Some fn ->
    bc_vector_entries mt dict api size -∗ fntbl_entry (vk_size dict) impl_PyDict_GET_SIZE -∗
    check_spec runtime owned t (mt_check mt) -∗
    vector_callbacks m runtime receiver owned address resolve -∗
    kw_inputs fn p a k f args keywords w -∗
    receiver p f -∗ receiver a args -∗ live_argument receiver k keywords -∗ runtime w None -∗
    WP bc_vector_call api t (fn_loc fn) p a k {{ packed_response p a k f args keywords w }}.
  Proof.
    iIntros (Hroute Hfn) "Hcode Hsize Hcheck Hcallbacks Hinputs Hp Ha Hk Hw".
    destruct keywords as [kw|].
    - iDestruct "Hk" as "[%Hk Hk]".
      iDestruct ("Hinputs" with "Ha Hk Hw") as (q xs kws) "(Htuple & Hdict & Hresume)".
      iApply (wp_wand _ _ _ (kw_out m runtime receiver owned p a k f args kw w)
        with "[-]").
      { iApply (wp_vectorcall_kwargs with "Hcode Hsize Htuple Hdict").
        iIntros "Hdict". iDestruct ("Hresume" with "Hdict") as "Hbranch".
        rewrite /kw_words. destruct (bool_decide (Z.of_nat (length kws) = 0)).
        - by iApply (kw_direct_empty m runtime receiver owned address resolve
            _ _ _ _ _ _ _ _ _ _ Hroute Hfn with "Hcallbacks Hp Hbranch").
        - iIntros (v Hv) "Htuple".
          by iApply (kw_direct_expand m runtime receiver owned address mt dict t
            fn p a k f args kw q xs kws w v Hroute Hv
            with "Hcheck Hp Htuple Hbranch"). }
      iIntros (ret) "(Hp & Ha & Hk & Hout)". by iFrame.
    - iDestruct "Hk" as %->.
      iDestruct (bc_selected m runtime receiver owned address resolve p a f args fn w Hroute Hfn
        with "Hcallbacks Hinputs Hp Ha Hw") as (q xs) "[Htuple Hdirect]".
      iPoseProof (wp__PyVectorcall_Call with "Hcode Htuple Hdirect") as "Hcall".
      iApply (wp_wand with "Hcall").
      iIntros (ret) "(Hp & Ha & Hout)". by iFrame.
  Qed.
End Contents.
