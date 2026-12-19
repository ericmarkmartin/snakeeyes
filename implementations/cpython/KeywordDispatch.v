From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import Fields Payload TypeOps VectorDispatchFrame
  VectorDictFrame MakeTpCallFrame PrependCopy BoundVectorLoan BoundVector
  DictCountCode DictCount KeywordFrame KeywordProtocol KeywordTuple.

Local Open Scope Z_scope.

Section Dispatch.
  Context `{!refinedcG Σ}.

  Definition kw_words dict check t fn p a k q xs m (Φ : val -> iProp Σ) :=
    if bool_decide (m = 0) then bc_direct fn p a q xs Φ
    else (∀ v, ⌜val_to_Z v i64 = Some (Z.of_nat (length xs))⌝ -∗
      pp_tuple a q xs -∗ kw_unpack dict check t fn p (pp_source a) k v (length xs) Φ)%I.

  (* Non-null keyword dictionary. The length loan ends before either
     branch. Mutation during the callback need not preserve the count. *)
  Theorem wp_vectorcall_kwargs mt dict api size t fn p a k q xs m Φ :
    bc_vector_entries mt dict api size -∗ fntbl_entry (vk_size dict) impl_PyDict_GET_SIZE -∗
    pp_tuple a q xs -∗ dict_size k m -∗
    (dict_size k m -∗ kw_words dict (mt_check mt) t fn p a k q xs m Φ) -∗
    WP bc_vector_call api t fn p a k {{ Φ }}.
  Proof.
    iIntros "(Hfn & #Hsize & #Hread) #Hdict (#Hb & Hlength & Hitems) Hused Hnext".
    iApply (wp_kw_frame with "Hfn"). iIntros (r c d Hl Ha Hk) "Hparams Ha Hk Hn Htemps".
    vd_jump. wps_bind.
    iPoseProof (read_PyTuple_GET_SIZE _ _ a (Z.of_nat (length xs))
      with "Hread Hsize") as "#Htuple".
    iPoseProof (read_size_call _ _ _ _ _ Ha with "Htuple") as "#Hcount".
    iApply ("Hcount" with "[$Ha $Hlength]"). iIntros (v Hv) "[Ha Hlength]".
    iApply (wps_store _ _ _ (IntOp i64) with "Hn"); first exact (val_to_Z_length _ _ _ Hv).
    iIntros (_) "Hn". wps_bind.
    iPoseProof (read_no_keywords _ d k m Hk with "Hdict") as "#Hguard".
    iApply ("Hguard" with "[$Hk $Hused]"). iIntros (u Hu) "[Hk Hused]".
    iDestruct ("Hnext" with "Hused") as "Hnext".
    rewrite /kw_words. destruct (bool_decide (m = 0)).
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      by iApply (wps_kw_direct _ _ _ _ _ _ _ _ _ _ q xs _ _ Hl Ha Hk Hv
        with "Hparams Ha Hk Hn Htemps [$Hb $Hlength $Hitems] Hnext").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. vd_jump.
      iApply (wps_kw_tuple _ _ _ _ _ _ _ _ _ _ _ _ _ Hl Ha Hk Hv ltac:(lia)
        with "Hparams Ha Hk Hn Htemps Hb").
      by iApply ("Hnext" with "[] [$Hb $Hlength $Hitems]").
  Qed.
End Dispatch.
