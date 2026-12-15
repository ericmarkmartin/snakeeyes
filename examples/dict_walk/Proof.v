From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Collections DictWalk.
From SnakeEyes.Iris Require Import Contract DictWalk.
From SnakeEyes.CAPI Require Import Unary Binary Forward Stack Ssize Reference Output DictWalk.
From SnakeEyes.Examples.DictWalk Require Import Code.

Local Open Scope string_scope.

Definition count_blocks api (a pos count : loc) :=
  subst_stmt [("receiver", val_of_loc a); ("pos", val_of_loc pos); ("count", val_of_loc count)]
    <$> f_code (impl_client_entry_count api).

Ltac count_jump :=
  iApply wps_goto; [by rewrite /count_blocks lookup_fmap /=|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : walk_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  Lemma wp_validate client api :
    fntbl_entry client (impl_client_validate_keywords api) -∗
    keyword_spec model runtime receiver api -∗ keyword_spec model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p x w) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_proxy client api :
    fntbl_entry client (impl_client_dict_proxy api) -∗
    dict_proxy_spec model runtime receiver owned_ref api -∗
    dict_proxy_spec model runtime receiver owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p x w) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "Hp Hw").
  Qed.

  Local Notation next_spec := (dict_next_spec model runtime receiver live address).

  Lemma wp_dict_next client api :
    fntbl_entry client (impl_client_dict_next api) -∗ next_spec api -∗ next_spec client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p pos k v k0 v0 obj w err xs i Hxs Hbound)
      "Hp Hw Hpos Hk Hv".
    iPoseProof ("Hapi" $! p pos k v k0 v0 obj w err xs i with
      "[//] [//] Hp Hw Hpos Hk Hv") as "Hcall".
    iApply (wp_forward [("receiver", PtrOp); ("pos", PtrOp); ("key", PtrOp); ("value", PtrOp)]
      client api [val_of_loc p; val_of_loc pos; val_of_loc k; val_of_loc v] with "Hfn Hcall");
      [check_forwarder|check_arguments].
  Qed.

  Definition count_post a pos count p obj w err total v : iProp Σ :=
    (a ↦|void*| ∗ pos ↦|it_layout ssize_t| ∗ count ↦|it_layout ssize_t| ∗
     ⌜val_to_Z v ssize_t = Some total⌝ ∗ receiver p obj ∗ runtime w err)%I.

  (* The position may jump over holes. The loop variant is the length
     of the remaining live projection. The counter plus that length
     stays equal to the original number of entries. *)
  Local Lemma wps_count api a pos count p obj w err xs todo total i cv n :
    positions model w obj = Some xs -> Z.of_nat (length xs) <= max_int ssize_t ->
    total ∈ ssize_t -> has_layout_loc a void* -> has_layout_loc count (it_layout ssize_t) ->
    0 <= i -> remaining xs i = todo -> total = (n + Z.of_nat (length todo))%Z ->
    val_to_Z cv ssize_t = Some n ->
    next_spec api -∗ a ↦ val_of_loc p -∗ number pos i -∗ count ↦ cv -∗
    receiver p obj -∗ runtime w err -∗
    WPs Goto "#1" {{ count_blocks api a pos count, count_post a pos count p obj w err total }}.
  Proof.
    intros Hxs Hbound Htotal Ha Hcount. revert i cv n.
    induction todo as [todo IH] using
      (well_founded_induction (well_founded_ltof _ (@length (O * O)))).
    intros i cv n Hi Htodo Hlen Hcv.
    iIntros "#Hapi Ha Hpos Hcount Hp Hw". count_jump.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Ha");
      [by right|apply val_to_of_loc|exact Ha|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Ha". rewrite mem_cast_id_loc.
    do 3 (iApply @wp_value; simpl).
    iPoseProof (wp_next_count model runtime receiver live address api p pos obj w err xs i Hxs Hbound
      with "Hapi Hp Hw Hpos") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "(Hp & Hw & Hpos)".
    have Hprogress := next_progress xs i Hi.
    destruct (dict_next xs i) as [[j [k x]]|].
    - destruct Hprogress as [[Hj _] Htail]. rewrite Htail in Htodo. subst todo.
      have Hlt : n < total by rewrite length_cons Nat2Z.inj_succ in Hlen; lia.
      iDestruct "Hpos" as "[%Hv Hpos]". iApply (wps_if _ _ _ _ _ _ _ _ Hv).
      count_jump. iApply (wps_increment _ _ _ _ _ _ _ Hcount Hcv Hlt Htotal with "Hcount").
      iIntros (next Hnext) "Hcount".
      iApply (IH (remaining xs j) ltac:(rewrite /ltof length_cons; lia) j next (n+1)%Z
        with "Hapi Ha Hpos Hcount Hp Hw"); [lia|done| |done].
      rewrite length_cons Nat2Z.inj_succ in Hlen. lia.
    - rewrite Hprogress in Htodo. subst todo. simpl in Hlen.
      replace total with n by lia.
      iDestruct "Hpos" as "[%Hv Hpos]". iApply (wps_if _ _ _ _ _ _ _ _ Hv).
      count_jump. wps_bind. iApply (wp_int_local _ _ _ _ _ Hcount Hcv with "Hcount").
      iIntros "Hcount". iApply wps_return.
      iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
      iDestruct (forget_int _ _ _ _ Hcount Hcv with "Hcount") as "Hcount".
      iDestruct (number_layout with "Hpos") as "Hpos". by iFrame.
  Qed.

  Theorem wp_entry_count client api p obj w err xs :
    positions model w obj = Some xs -> Z.of_nat (length xs) <= max_int ssize_t ->
    fntbl_entry client (impl_client_entry_count api) -∗ next_spec api -∗
    receiver p obj -∗ runtime w err -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v ssize_t = Some (Z.of_nat (length (live_entries xs)))⌝ ∗
      receiver p obj ∗ runtime w err }}.
  Proof.
    iIntros (Hxs Hbound) "Hfn #Hapi Hp Hw".
    have Htotal : Z.of_nat (length (live_entries xs)) ∈ ssize_t.
    { have Hlen := live_length xs. have Hzero : 0 ∈ ssize_t by done.
      destruct Hzero. split; lia. }
    iApply (wp_call (val_of_loc client) [val_of_loc p] with "Hfn").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst. inversion Htail; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|pos [|count [|? ?]]]; try discriminate. simpl.
      iDestruct "Hargs" as "[Ha _]". iDestruct "Hlocals" as "(Hpos & Hcount & _)".
      iExists (count_post a pos count p obj w err (Z.of_nat (length (live_entries xs)))).
      iSplitL "Ha Hpos Hcount Hp Hw"; last first.
      { iIntros (v) "(Ha & Hpos & Hcount & Hv)". by iFrame. }
      count_jump.
      iApply (wps_store _ _ _ (IntOp ssize_t) with "Hpos"); first done.
      iIntros (Hpos) "Hpos". iApply (wps_store _ _ _ (IntOp ssize_t) with "Hcount"); first done.
      iIntros (Hcount) "Hcount".
      iApply (wps_count _ _ _ _ _ _ _ _ _ (live_entries xs) _ 0 _ 0 Hxs Hbound Htotal Ha Hcount
        with "Hapi Ha [Hpos] Hcount Hp Hw"); try done.
      iExists (i2v 0 ssize_t). by iFrame.
  Qed.
  Definition next_value_post p pos obj w err xs i v : iProp Σ :=
    (receiver p obj ∗ runtime w err ∗
      match dict_next xs i with
      | None => number pos i ∗ optional_ref owned_ref None v
      | Some (j,(_,item)) => number pos j ∗ optional_ref owned_ref (Some item) v
      end)%I.

  (* Promote a borrowed value before any call that may invalidate it.
     On exhaustion the slot still has its uninitialized contents. *)
  Lemma wp_next_value client next retain p pos obj w err xs i :
    positions model w obj = Some xs -> Z.of_nat (length xs) <= max_int ssize_t ->
    fntbl_entry client (impl_client_next_value next retain) -∗ next_spec next -∗
    xnewref_spec runtime owned_ref live address retain -∗
    receiver p obj -∗ runtime w err -∗ number pos i -∗
    WP call_pair client p pos {{ next_value_post p pos obj w err xs i }}.
  Proof.
    iIntros (Hxs Hbound) "Hfn #Hnext #Hretain Hp Hw Hpos".
    iApply (wp_call (val_of_loc client) [val_of_loc p; val_of_loc pos] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length.
      constructor; [apply val_of_loc_n_length | constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_cons_inv_r with "Hlocals") as (slot rest ->) "[Hslot Hrest]".
      iDestruct (big_sepL2_nil_inv_r with "Hrest") as %->.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? extra ? Hb Hextra]; subst. inversion Hextra; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hb & _)".
      iDestruct "Hslot" as (old Hold Hslot) "Hslot".
      iExists (λ v, (a ↦|void*| ∗ b ↦|void*| ∗ slot ↦|void*| ∗
        next_value_post p pos obj w err xs i v)%I).
      iSplitL "Ha Hb Hslot Hp Hw Hpos"; last first.
      { iIntros (v) "(Ha & Hb & Hslot & Hv)". by iFrame. }
      iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_deref with "Ha");
        [by right|apply val_to_of_loc|exact Ha|apply val_of_loc_n_length|].
      iNext. iIntros (st) "Ha". rewrite mem_cast_id_loc.
      iApply (wp_deref with "Hb");
        [by right|apply val_to_of_loc|exact Hb|apply val_of_loc_n_length|].
      iNext. iIntros (st') "Hb". rewrite mem_cast_id_loc.
      do 2 (iApply @wp_value; simpl).
      iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
      iDestruct (forget_pointer _ _ Hb with "Hb") as "Hb".
      iPoseProof ("Hnext" $! p pos NULL_loc slot None (Some old) obj w err xs i
        with "[//] [//] Hp Hw Hpos [//] [Hslot]") as "Hcall".
      { rewrite /borrow_output. by iFrame. }
      iApply (wp_wand with "Hcall"). iIntros (status) "Hpost".
      iDestruct "Hpost" as (found Hv) "(Hp & Hw & Hresult)".
      iApply (wps_if _ _ _ _ _ _ _ _ Hv).
      destruct (dict_next xs i) as [[j [k x]]|] eqn:Hstep;
        iDestruct "Hresult" as "(-> & Hpos & _ & Hslot)"; simpl.
      + iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iDestruct "Hslot" as (v [Hl Hborrow]) "Hslot".
        destruct Hborrow as [Hlive [Haddr Hnz]].
        destruct (ptr_layout _ _ Haddr) as [Hval Hcast].
        iApply (wp_deref with "Hslot"); [by right|apply val_to_of_loc|exact Hl|done|].
        iNext. iIntros (st'') "Hslot". rewrite Hcast.
        iPoseProof ("Hretain" $! v (Some x) w err with "[] Hw") as "Hcall".
        { iPureIntro. repeat split; assumption. }
        iApply (wp_wand with "Hcall"). iIntros (r) "(_ & Href & Hw)".
        iApply wps_return. rewrite /next_value_post Hstep. by iFrame.
      + iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_return. rewrite /next_value_post Hstep.
        iDestruct "Hslot" as "[_ Hslot]". iFrame. eauto using val_to_of_loc.
  Qed.
End Clients.
