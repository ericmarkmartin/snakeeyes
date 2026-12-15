From iris.algebra Require Import auth frac gmap.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Constants.
From SnakeEyes.CAPI Require Import Unary Binary Reference Constants.
From SnakeEyes.Examples.Constants Require Import Code Proof.
From SnakeEyes.CPython Require Import IdentityCode.

Section Objects.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  (* Caesium compares numeric addresses of valid object pointers. Both
     requirements concern a single state, so address reuse remains possible. *)
  Definition separate_addresses : iProp Σ :=
    (□ ∀ w err x y, ⌜live w x⌝ -∗ ⌜live w y⌝ -∗ runtime w err -∗
      ⌜(address w x).2 = (address w y).2 -> x = y⌝)%I.

  Definition live_allocations : iProp Σ :=
    (□ ∀ w err x, ⌜live w x⌝ -∗ runtime w err -∗
      loc_in_bounds (address w x) 0 ∗ alloc_alive_loc (address w x))%I.

  Lemma live_bounds w err x :
    live w x -> live_allocations -∗ runtime w err -∗ loc_in_bounds (address w x) 0.
  Proof.
    iIntros (Hx) "#Hmem Hw".
    iDestruct ("Hmem" $! w err x with "[] Hw") as "[$ _]". done.
  Qed.

  Lemma live_alive w err x :
    live w x -> live_allocations -∗ runtime w err -∗ alloc_alive_loc (address w x).
  Proof.
    iIntros (Hx) "#Hmem Hw".
    iDestruct ("Hmem" $! w err x with "[] Hw") as "[_ $]". done.
  Qed.

  Lemma wp_Py_Is api :
    separate_addresses -∗ live_allocations -∗ fntbl_entry api impl_Py_Is -∗
    identity_spec runtime live address api.
  Proof.
    iIntros "#Hdistinct #Hmem #Hfn !>" (p q x y w err Hx Hy) "Hw".
    destruct Hx as (Hx & Hp & _). destruct Hy as (Hy & Hq & _).
    rewrite val_to_of_loc in Hp. rewrite val_to_of_loc in Hq.
    injection Hp as ->. injection Hq as ->.
    iDestruct ("Hdistinct" $! w err x y with "[] [] Hw") as %Hseparate; try done.
    iDestruct (live_bounds w err x Hx with "Hmem Hw") as "#Hpx".
    iDestruct (live_bounds w err y Hy with "Hmem Hw") as "#Hpy".
    iApply (wp_call (val_of_loc api) [val_of_loc (address w x); val_of_loc (address w y)] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length.
      constructor; [apply val_of_loc_n_length | constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? rest ? Ha Hrest]; subst.
      inversion Hrest as [|b ? tail ? Hb Htail]; subst.
      inversion Htail; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hb & _)".
      iExists (λ v, (a ↦|void*| ∗ b ↦|void*| ∗ identity_post runtime x y w err v)%I).
      iSplitL "Ha Hb Hw"; last first.
      { iIntros (v) "(Ha & Hb & Hpost)". by iFrame. }
      iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
      iNext. rewrite /subst_stmt /subst_l /subst /=.
      wps_bind. wp_bind.
      iApply (wp_deref with "Ha");
        [by right | apply val_to_of_loc | exact Ha | apply val_of_loc_n_length |].
      iNext. iIntros (st) "Ha". wp_bind. rewrite mem_cast_id_loc.
      iApply (wp_deref with "Hb");
        [by right | apply val_to_of_loc | exact Hb | apply val_of_loc_n_length |].
      iNext. iIntros (st') "Hb". rewrite mem_cast_id_loc.
      iApply (wp_ptr_relop with "Hpx Hpy");
        [apply val_to_of_loc | apply val_to_of_loc | apply val_of_Z_bool | done |].
      (* The two operands can alias. The additive conjunction in
         wp_ptr_relop lets all three obligations use the same heap. *)
      iSplit. { iApply (live_alive w err x Hx with "Hmem Hw"). }
      iSplit. { iApply (live_alive w err y Hy with "Hmem Hw"). }
      iNext. iApply wps_return.
      iSplitL "Ha". { iExists (val_of_loc (address w x)). iFrame. eauto using val_of_loc_n_length. }
      iSplitL "Hb". { iExists (val_of_loc (address w y)). iFrame. eauto using val_of_loc_n_length. }
      iFrame "Hw". iPureIntro. eexists. split; [apply i2v_bool_Some|].
      unfold identity. case_bool_decide as Heq.
      + left. split; [by apply Hseparate|done].
      + right. split; [by intros ->|done].
  Qed.

  Corollary wp_linked_identity client api :
    separate_addresses -∗ live_allocations -∗
    fntbl_entry api impl_Py_Is -∗ fntbl_entry client (impl_client_is api) -∗
    identity_spec runtime live address client.
  Proof.
    iIntros "Hdistinct Hmem Hfn Hclient".
    iApply (wp_identity with "Hclient"). iApply (wp_Py_Is api with "Hdistinct Hmem Hfn").
  Qed.
End Objects.

(* The CPython translation unit uses the address of the None object
   directly. The two boolean objects have type PyLongObject, so their
   addresses are first cast to PyObject pointers. *)
Definition singleton_code op :=
  match op with
  | IsNone => impl_Py_IsNone
  | IsTrue => impl_Py_IsTrue
  | IsFalse => impl_Py_IsFalse
  end.

Definition global_expression op (g : loc) : expr :=
  match op with
  | IsNone => Val g
  | IsTrue | IsFalse => UnOp (CastOp PtrOp) PtrOp (Val g)
  end.

Section Singletons.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : constant_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  Definition singleton_address op g :=
    forall w, borrowed live address w (Some (constant_object model (singleton_of op))) (val_of_loc g).

  Local Lemma wp_global op g (Φ : val -> iProp Σ) :
    Φ (val_of_loc g) -∗ WP global_expression op g {{ Φ }}.
  Proof.
    iIntros "H". destruct op.
    - iApply @wp_value. done.
    - iApply wp_cast_loc; [apply val_to_of_loc|]. by iNext.
    - iApply wp_cast_loc; [apply val_to_of_loc|]. by iNext.
  Qed.

  Local Lemma global_subst op g arg :
    subst "x" (val_of_loc arg) (global_expression op g) = global_expression op g.
  Proof. destruct op; done. Qed.

  Lemma wp_Py_IsSingleton op g api f :
    singleton_address op g ->
    separate_addresses runtime live address -∗
    live_allocations runtime live address -∗ fntbl_entry api impl_Py_Is -∗
    fntbl_entry f (singleton_code op g api) -∗ singleton_spec model runtime live address op f.
  Proof.
    iIntros (Hg) "Hdistinct Hmem His #Hfn".
    iPoseProof (wp_Py_Is runtime live address api with "Hdistinct Hmem His") as "#Hidentity".
    iIntros "!>" (v x w err Hx) "Hw".
    destruct Hx as (Hlive & Hv & Hnz).
    destruct (val_of_to_loc _ _ Hv) as [-> | [_ Heq]]; last by rewrite Heq in Hnz.
    iPoseProof ("Hidentity" $! (address w x) g x (constant_object model (singleton_of op)) w err
      with "[] [] Hw") as "Hcall".
    - iPureIntro. split; [done | split; [apply val_to_of_loc|done]].
    - iPureIntro. apply Hg.
    - have Hbody : singleton_code op g api = unary_function "x"
        (Return (Call (Val api) [@{expr} use{PtrOp} ("x"); global_expression op g ]))%E
        by destruct op; done.
      rewrite Hbody. iApply (wp_unary with "Hfn").
      iIntros (frame blocks Hframe) "Harg".
      rewrite /subst_stmt /subst_l /subst /=. fold subst. rewrite global_subst.
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_deref with "Harg");
        [by right | apply val_to_of_loc | exact Hframe | apply val_of_loc_n_length |].
      iNext. iIntros (st) "Harg". rewrite mem_cast_id_loc. iApply wp_global.
      iApply (wp_wand with "Hcall"). iIntros (result) "Hpost". iApply wps_return.
      iFrame "Hpost". iExists (val_of_loc (address w x)). iFrame. eauto using val_of_loc_n_length.
  Qed.

  Corollary wp_linked_singleton op g api f client :
    singleton_address op g ->
    separate_addresses runtime live address -∗
    live_allocations runtime live address -∗ fntbl_entry api impl_Py_Is -∗
    fntbl_entry f (singleton_code op g api) -∗ fntbl_entry client (singleton_client op f) -∗
    singleton_spec model runtime live address op client.
  Proof.
    iIntros (Hg) "Hdistinct Hmem His Hfn #Hclient".
    iPoseProof (wp_Py_IsSingleton op g api f Hg with "Hdistinct Hmem His Hfn") as "#Htest".
    iIntros "!>" (v x w err Hx) "Hw".
    destruct Hx as (Hlive & Hv & Hnz).
    destruct (val_of_to_loc _ _ Hv) as [-> | [_ Heq]]; last by rewrite Heq in Hnz.
    iApply (wp_singleton with "Hclient Htest Hw").
    split; [done | split; [apply val_to_of_loc|done]].
  Qed.
End Singletons.

(* A sufficient memory representation. Own the first byte of each live
   object, with arbitrary contents. The other bytes and the interpreter's
   logical resources can be supplied by the frame. *)
Section Heap.
  Context `{!refinedcG Σ}.

  Definition occupied (p : loc) : iProp Σ := (∃ b, p ↦ [b])%I.

  (* Caesium indexes heap bytes by numeric address. Exclusive ownership
     rules out equal addresses even for pointers of different provenance. *)
  Lemma occupied_separate (p q : loc) :
    occupied p -∗ occupied q -∗ ⌜p.2 <> q.2⌝.
  Proof.
    iIntros "Hp Hq". iDestruct "Hp" as (b) "Hp". iDestruct "Hq" as (c) "Hq".
    rewrite !heap_mapsto_cons_mbyte.
    iDestruct "Hp" as "[Hp _]". iDestruct "Hq" as "[Hq _]".
    rewrite heap_mapsto_mbyte_eq.
    iDestruct "Hp" as (i _) "Hp". iDestruct "Hq" as (j _) "Hq".
    iDestruct (own_valid_2 with "Hp Hq") as %Hvalid. iPureIntro.
    intros Heq. rewrite -auth_frag_op auth_frag_valid Heq singleton_op singleton_valid in Hvalid.
    destruct Hvalid as [[Hfrac _] _].
    apply (Qp.not_add_le_l 1 1). exact Hfrac.
  Qed.

  Context {O : Type}.
  Variable base : O -> loc.

  Definition blocks (xs : list O) : iProp Σ :=
    ([∗ list] x ∈ xs, occupied (base x))%I.

  Lemma block_lookup xs x : x ∈ xs -> blocks xs -∗ occupied (base x).
  Proof.
    intros Hin. apply list_elem_of_lookup in Hin as [i Hi].
    iIntros "Hblocks". iApply (big_sepL_lookup with "Hblocks"). exact Hi.
  Qed.

  Lemma blocks_injective xs x y :
    x ∈ xs -> y ∈ xs ->
    blocks xs -∗ ⌜(base x).2 = (base y).2 -> x = y⌝.
  Proof.
    induction xs as [|z xs IH]; [set_solver|].
    rewrite !elem_of_cons.
    intros [->|Hx] [->|Hy]; iIntros "[Hz Hrest]".
    - done.
    - iDestruct (block_lookup xs y Hy with "Hrest") as "Hy".
      iDestruct (occupied_separate with "Hz Hy") as %Hne. done.
    - iDestruct (block_lookup xs x Hx with "Hrest") as "Hx".
      iDestruct (occupied_separate with "Hx Hz") as %Hne. done.
    - by iApply (IH Hx Hy with "Hrest").
  Qed.
End Heap.

Section Concrete.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable frame : W -> option E -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  Definition object_heap w err : iProp Σ :=
    (frame w err ∗ ∃ xs, ⌜∀ x, live w x -> x ∈ xs⌝ ∗ blocks (address w) xs)%I.

  Lemma heap_separate : ⊢ separate_addresses object_heap live address.
  Proof.
    iIntros "!>" (w err x y Hx Hy) "[_ H]".
    iDestruct "H" as (xs Hall) "Hblocks".
    iApply (blocks_injective with "Hblocks"); by apply Hall.
  Qed.

  Lemma heap_live : ⊢ live_allocations object_heap live address.
  Proof.
    iIntros "!>" (w err x Hx) "[_ H]".
    iDestruct "H" as (xs Hall) "Hblocks".
    iDestruct (block_lookup _ xs x (Hall x Hx) with "Hblocks") as (b) "Hcell".
    iDestruct (heap_mapsto_loc_in_bounds_0 with "Hcell") as "#Hbounds".
    iFrame "Hbounds". iApply (heap_mapsto_alive with "Hcell"). done.
  Qed.

  Corollary wp_identity_on_heap client api :
    fntbl_entry api impl_Py_Is -∗ fntbl_entry client (impl_client_is api) -∗
    identity_spec object_heap live address client.
  Proof.
    iIntros "Hfn Hclient".
    iApply (wp_linked_identity with "[] [] Hfn Hclient");
      [iApply heap_separate|iApply heap_live].
  Qed.

  Corollary wp_singleton_on_heap model op g api f client :
    singleton_address model live address op g ->
    fntbl_entry api impl_Py_Is -∗ fntbl_entry f (singleton_code op g api) -∗
    fntbl_entry client (singleton_client op f) -∗
    singleton_spec model object_heap live address op client.
  Proof.
    iIntros (Hg) "His Hfn Hclient".
    iApply (wp_linked_singleton with "[] [] His Hfn Hclient");
      [done|iApply heap_separate|iApply heap_live].
  Qed.
End Concrete.
