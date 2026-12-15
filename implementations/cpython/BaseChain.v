From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary.
From SnakeEyes.CPython Require Import Fields TruthDispatch TypeChecks Probe TypeCode TypeOps.

Local Open Scope string_scope.

Fixpoint contains_type (base : loc) (types : list loc) : bool :=
  match types with
  | [] => false
  | t :: rest => same_type t base || contains_type base rest
  end.

(* During initialization a type may have no MRO tuple. CPython follows
   tp_base pointers until it sees the requested address or reaches NULL.
   The latter case accepts PyBaseObject_Type. *)
Definition chain_result t rest base root :=
  contains_type base (t :: rest) || same_type base root.

Definition base_blocks root := local_blocks (impl_type_is_subtype_base_chain root) "a" "b".

Section BaseChain.
  Context `{!refinedcG Σ}.

  Fixpoint base_links t (rest : list loc) : iProp Σ :=
    (ptr_field t struct__typeobject "tp_base" (hd NULL_loc rest) ∗
     match rest with
     | [] => emp
     | next :: tail => base_links next tail
     end)%I.

  Lemma expose_link t rest :
    base_links t rest ⊣⊢
      (ptr_field t struct__typeobject "tp_base" (hd NULL_loc rest) ∗
       match rest with [] => emp | next :: tail => base_links next tail end)%I.
  Proof. by destruct rest. Qed.

  Definition base_chain root t base result : iProp Σ :=
    (∃ R rest, ⌜result = chain_result t rest base root⌝ ∗ R ∗
       valid_pointer R base ∗ valid_pointer R root ∗ live_types R (t :: rest) ∗
       base_links t rest)%I.

  Lemma read_location (q : loc) : ⊢ reads_ptr (Σ:=Σ) emp (Val q) q.
  Proof.
    iIntros "!>" (Φ) "_ HΦ". iApply @wp_value. by iApply "HΦ".
  Qed.

  Local Ltac base_jump :=
    iApply wps_goto; [by rewrite /base_blocks /local_blocks lookup_fmap /=|iNext];
    rewrite /subst_stmt /subst_l /subst /=.

  Lemma wps_follow_base root a b t rest base R (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> has_layout_loc b void* ->
    valid_pointer R base -∗ valid_pointer R root -∗ live_types R (t :: rest) -∗
    R -∗ base_links t rest -∗ a ↦ val_of_loc t -∗ b ↦ val_of_loc base -∗
    (∀ v, ⌜val_to_Z v i32 = Some (bool_to_Z (chain_result t rest base root))⌝ -∗
      R -∗ base_links t rest -∗ Φ v) -∗
    WPs Goto "#2" {{ base_blocks root a b, local_post a b Φ }}.
  Proof.
    revert t. induction rest as [rest IH] using
      (well_founded_induction (well_founded_ltof _ (@length loc))).
    intros t Ha Hb. iIntros "#Hbase #Hroot [#Ht #Hrest] HR Hlinks Ha Hb HΦ".
    iPoseProof (read_local a t Ha) as "#Hfirst".
    iPoseProof (read_local b base Hb) as "#Hsecond".
    iPoseProof (read_type_equal with "Ht Hbase Hfirst Hsecond") as "#Htest".
    base_jump. wps_bind.
    iApply ("Htest" with "[$Ha $Hb $HR]"). iIntros (v Hv) "(Ha & Hb & HR)".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv).
    destruct (same_type t base) eqn:Hsame.
    - base_jump. iApply wps_return.
      iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
      iSplitL "Hb"; first by iApply (forget_pointer with "Hb").
      iApply ("HΦ" with "[] HR Hlinks"). by rewrite /chain_result /= Hsame.
    - base_jump. base_jump. wps_bind.
      iEval (rewrite expose_link) in "Hlinks". iDestruct "Hlinks" as "[Hlink Htail]".
      iPoseProof (read_field _ _ _ struct__typeobject "tp_base" (hd NULL_loc rest)
        ltac:(by eexists) with "Hfirst") as "#Hread".
      iApply ("Hread" with "[$Ha $Hlink]"). iIntros "[Ha Hlink]".
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iApply (wps_store _ _ _ PtrOp with "Ha"); [apply val_of_loc_n_length|].
      iIntros (_) "Ha". base_jump. wps_bind.
      iPoseProof (read_local a (hd NULL_loc rest) Ha) as "#Hnext".
      destruct rest as [|next tail].
      + iPoseProof (flag_function _ _ None with "Hnext") as "#Hnull".
        iApply ("Hnull" with "Ha"). iIntros (v' Hv') "Ha".
        iApply (wps_if _ _ _ _ _ _ _ _ Hv'). base_jump. wps_bind.
        iPoseProof (read_location root) as "#Hglobal".
        iPoseProof (read_type_equal with "Hbase Hroot Hsecond Hglobal") as "#Hlast".
        iApply ("Hlast" with "[$Hb $HR]"). iIntros (w Hw) "(Hb & _ & HR)".
        iApply wps_return.
        iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
        iSplitL "Hb"; first by iApply (forget_pointer with "Hb").
        iApply ("HΦ" with "[] HR [$Hlink]"). by rewrite /chain_result /= Hsame.
      + iPoseProof "Hrest" as "[#Hlive _]".
        iAssert (loc_in_bounds next 0) as "#Hbounds".
        { iDestruct ("Hlive" with "HR") as "[$ _]". }
        iPoseProof (flag_in_bounds with "Hbounds Hnext") as "#Hnonnull".
        iApply ("Hnonnull" with "Ha"). iIntros (v' Hv') "Ha".
        iApply (wps_if _ _ _ _ _ _ _ _ Hv').
        iApply (IH tail ltac:(rewrite /ltof /=; lia) next Ha Hb
          with "Hbase Hroot Hrest HR Htail Ha Hb").
        iIntros (w Hw) "HR Htail".
        iApply ("HΦ" with "[] HR [$Hlink $Htail]"). by rewrite /chain_result /= Hsame.
  Qed.

  Lemma read_base_chain api root t base result :
    fntbl_entry api (impl_type_is_subtype_base_chain root) -∗
    reads_flag (base_chain root t base result) (call_pair api t base) result.
  Proof.
    iIntros "#Hfn !>" (Φ) "Hchain HΦ".
    iDestruct "Hchain" as (R rest ->) "(HR & #Hbase & #Hroot & #Hlive & Hlinks)".
    iApply (wp_type_pair_named "a" "b" with "Hfn"); [done|done|done|].
    iIntros (a b Ha Hb) "Ha Hb". base_jump.
    iApply (wps_follow_base _ _ _ _ _ _ _ _ Ha Hb
      with "Hbase Hroot Hlive HR Hlinks Ha Hb").
    iIntros (v Hv) "HR Hlinks". iApply ("HΦ" with "[]"); first done.
    iExists R, rest. by iFrame "HR Hbase Hroot Hlive Hlinks".
  Qed.
End BaseChain.
