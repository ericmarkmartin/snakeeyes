From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Calls Methods VectorArguments VectorCall PackedArguments.
From SnakeEyes.CAPI Require Import Reference VectorCall.
From SnakeEyes.CPython Require Import CheckCall PrependCopy BoundVectorLoan BoundArguments
  VectorBridge MakeTpCallFrame SlotTpCallModel KeywordLoad.

Section Expansion.
  Context {W Key S E : Type} `{Countable Id, !refinedcG Σ}.
  Variable m : vector_model W Id Key S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable address : Id -> loc.
  Variable resolve : W -> Id -> option addr.

  Definition kw_out p a k f args kw w ret :=
    (receiver p f ∗ receiver a args ∗ receiver k kw ∗
      object_post runtime owned (apply_call (calls m) f (Some args) (Some kw) w) ret)%I.

  (* An empty dictionary bypasses argument preparation. Its identity
     remains part of the packed result relation. The callback only sees
     positional items, with one loan per occurrence. *)
  Definition kw_empty a k f args kw q xs w :=
    (⌜(q ≤ 1)%Qp ∧ ready m FunctionEntry w f None (VectorArgs xs []) ∧
       (∀ out after, call_function (methods m) f xs w out after ->
          invoke (calls m) VectorCall f (Some args) (Some kw) w out after)⌝ ∗
      bc_refs receiver address xs ∗ runtime w None ∗
      (∀ last err, pp_tuple a q (address <$> xs) -∗ bc_refs receiver address xs -∗
        runtime last err -∗ receiver a args ∗ receiver k kw ∗ runtime last err))%I.

  Lemma kw_direct_empty fn p a k f args kw q xs w :
    dispatch (calls m) w f = VectorCall -> resolve w f = Some fn ->
    vector_callbacks m runtime receiver owned address resolve -∗
    receiver p f -∗ kw_empty a k f args kw q xs w -∗
    bc_direct (fn_loc fn) p a q (address <$> xs) (kw_out p a k f args kw w).
  Proof.
    iIntros (Hroute Hresolve) "#Hcall Hp (%Hfacts & Hrefs & Hw & Hclose)".
    destruct Hfacts as (Hq & Hready & Hpacked).
    iIntros (u Hu) "Htuple".
    iAssert (⌜Z.of_nat (length xs) < VectorCount.offset_bit⌝)%I as %Hlen.
    { by iApply (bc_count with "Htuple"). }
    iDestruct (bc_tuple_loan with "Htuple") as "[Harray Hreturn]".
    iPoseProof ("Hcall" $! fn p (bc_vector_frame a q u) f None (VectorArgs xs []) w
      with "[] [] Hp [Hrefs Harray] Hw") as "Hinvoke"; [done|done| |].
    { rewrite bc_arguments; [by iFrame|done|done|done]. }
    iApply (wp_wand with "Hinvoke"). iIntros (r) "(Hp & Hparams & Hout)".
    iEval (rewrite (bc_arguments _ _ _ _ _ _ Hq Hlen Hu)) in "Hparams".
    iDestruct "Hparams" as "[Hrefs Harray]".
    iDestruct "Hout" as (out after Hrun) "Hnew".
    iDestruct (st_keep_result runtime owned with "Hnew") as "(_ & Hw & Hrestore)".
    iDestruct ("Hclose" with "(Hreturn Harray) Hrefs Hw") as "(Ha & Hk & Hw)".
    iFrame "Hp Ha Hk". iExists out, after. iSplit; last by iApply "Hrestore".
    iPureIntro. rewrite /apply_call Hroute. split; first by apply Hpacked. by destruct out.
  Qed.

  Definition kw_expand dict t fn p a k f args kw q xs kws w :=
    (∃ prepare release,
      ⌜expanded_refines m prepare release f args kw w⌝ ∗
      kw_saved m runtime receiver owned address prepare fn p f xs kws w ∗
      (∀ v, ⌜val_to_Z v i64 = Some (Z.of_nat (length (address <$> xs)))⌝ -∗
        pp_tuple a q (address <$> xs) -∗
        kw_load m runtime receiver address release dict prepare t (pp_source a) k v xs kws w
          (receiver a args ∗ receiver k kw)))%I.

  Lemma kw_direct_expand mt dict t fn p a k f args kw q xs kws w v :
    dispatch (calls m) w f = VectorCall ->
    val_to_Z v i64 = Some (Z.of_nat (length (address <$> xs))) ->
    check_spec runtime owned t (mt_check mt) -∗ receiver p f -∗
    pp_tuple a q (address <$> xs) -∗ kw_expand dict t fn p a k f args kw q xs kws w -∗
    KeywordProtocol.kw_unpack dict (mt_check mt) t (fn_loc fn) p (pp_source a) k v
      (length (address <$> xs)) (kw_out p a k f args kw w).
  Proof.
    iIntros (Hroute Hv) "Hcheck Hp Htuple (%prepare & %release & %Href & Hsaved & Hbuild)".
    iPoseProof ("Hbuild" $! v with "[//] Htuple") as "Hload". rewrite length_fmap.
    iApply (kw_load_apply with "Hcheck Hsaved Hp Hload").
    iIntros (r) "[Ha Hk] Hp Hpost". iFrame "Ha Hk Hp".
    iDestruct "Hpost" as (out after Hrun) "Hnew".
    iExists out, after. iFrame. iPureIntro. by eapply expanded_correct; eassumption.
  Qed.
End Expansion.
