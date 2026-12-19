From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Lookup OptionalStatus.
From SnakeEyes.CAPI Require Import Binary Stack Reference Status Lookup.
From SnakeEyes.CPython Require Import PresenceCode ReleaseCode Release.

Local Open Scope string_scope.

(* Both functions test for presence by consuming the result of
   an optional lookup. Only the second formal's spelling differs. *)
Definition checked_body kind get drop :=
  match kind with
  | Attribute => impl_PyObject_HasAttrWithError get drop
  | Item => impl_PyMapping_HasKeyWithError get drop
  end.

Definition checked_blocks get drop (a b slot rc : loc) :=
  subst_stmt [("obj",val_of_loc a); ("name",val_of_loc b);
    ("res",val_of_loc slot); ("rc",val_of_loc rc)] <$>
    f_code (impl_PyObject_HasAttrWithError get drop).

Section Presence.
  Context `{!refinedcG Σ}.
  Lemma wp_checked_frame kind get drop api p q (Φ : val -> iProp Σ) :
    fntbl_entry api (checked_body kind get drop) -∗
    (∀ a b slot rc, ⌜has_layout_loc a void*⌝ -∗ ⌜has_layout_loc b void*⌝ -∗
      a ↦ val_of_loc p -∗ b ↦ val_of_loc q -∗ slot ↦|void*| -∗ rc ↦|it_layout i32| -∗
      WPs Goto "#0" {{ checked_blocks get drop a b slot rc,
        λ v, a ↦|void*| ∗ b ↦|void*| ∗ slot ↦|void*| ∗ rc ↦|it_layout i32| ∗ Φ v }}) -∗
    WP call_pair api p q {{ Φ }}.
  Proof.
    iIntros "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [val_of_loc p; val_of_loc q] with "Hfn").
    - apply val_to_of_loc.
    - destruct kind; repeat constructor; apply val_of_loc_n_length.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      have Hargs : (f_args (checked_body kind get drop)).*2 = [(void*); (void*)]
        by destruct kind.
      rewrite Hargs in Hlayout.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst. inversion Hrest; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      have Htwo : length locals = 2%nat by rewrite Hlen; destruct kind.
      destruct locals as [|slot [|rc [|? ?]]]; try discriminate.
      iDestruct "Hargs" as "(Ha & Hb & _)".
      iPoseProof ("Hbody" $! a b slot rc with "[//] [//] Ha Hb") as "Hbody".
      iExists (λ v, (a ↦|void*| ∗ b ↦|void*| ∗ slot ↦|void*| ∗
        rc ↦|it_layout i32| ∗ Φ v)%I).
      iSplitL.
      + destruct kind; iDestruct "Hlocals" as "(Hm & Hrc & _)"; by iApply ("Hbody" with "Hm Hrc").
      + iIntros (v) "(Ha & Hb & Hslot & Hrc & HΦ)". destruct kind; simpl; by iFrame.
  Qed.

  (* A linear continuation can expose a more precise count or
     finalizer just for the result actually produced at this site. *)
  Definition presence_path (get drop p q : loc) (Φ : val -> iProp Σ) :=
    (∀ slot : loc, slot ↦|void*| -∗
      WP Call (Val get) [Val p;Val q;Val slot] {{ v, ∃ (ptr : loc) z,
        ⌜val_to_Z v i32 = Some z⌝ ∗ slot ↦ val_of_loc ptr ∗
        WP Call (Val drop) [Val ptr] {{ _, Φ v }} }})%I.

  Lemma wp_presence_path kind get drop api p q (Φ : val -> iProp Σ) :
    fntbl_entry api (checked_body kind get drop) -∗
    presence_path get drop p q Φ -∗ WP call_pair api p q {{ Φ }}.
  Proof.
    iIntros "Hfn Hnext".
    iApply (wp_checked_frame with "Hfn").
    iIntros (a b slot rc Ha Hb) "Ha Hb Hslot Hrc".
    iDestruct (heap_mapsto_layout_has_layout with "Hslot") as %Hslot.
    iApply wps_goto. { rewrite /checked_blocks lookup_fmap lookup_insert. done. }
    iNext. rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply @wp_value. simpl.
    iApply (wp_wand with "(Hnext Hslot)").
    iIntros (v) "H". iDestruct "H" as (ptr z Hv) "[Hslot Hrelease]".
    iApply (wps_store _ _ rc (IntOp i32) v _ with "Hrc"); first exact (val_to_Z_length _ _ _ Hv).
    iIntros (Hrc) "Hrc". wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl. wp_bind.
    iApply (wp_ptr_local _ _ _ Hslot with "Hslot"). iIntros "Hslot".
    iApply (wp_cast_loc _ _ ptr); first apply val_to_of_loc. iNext.
    iApply (wp_wand with "Hrelease").
    iIntros (ignored) "Hpost". iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    wps_bind. iApply (wp_int_local _ _ _ _ _ Hrc Hv with "Hrc"). iIntros "Hrc".
    iApply wps_return. iFrame "Hpost".
    iDestruct (forget_pointer _ _ Ha with "Ha") as "$".
    iDestruct (forget_pointer _ _ Hb with "Hb") as "$".
    iDestruct (forget_pointer _ _ Hslot with "Hslot") as "$".
    by iApply (forget_int _ _ _ _ Hrc Hv with "Hrc").
  Qed.

  Context {W O E : Type}.
  Variable model : lookup_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable unicode : W -> O -> Prop.
  Variable release : O -> option E -> W -> W -> Prop.
  Hypothesis clean : ∀ x w t, release x None w t -> discard_value model x w t.

  Lemma wp_checked_drop kind drop p q x n w raw mid ptr v :
    val_to_Z v i32 = Some (optional_status raw) ->
    decref_spec runtime owned release drop -∗
    optional_post model runtime receiver owned kind p q x n w raw mid (val_of_loc ptr) -∗
    WP Call (Val drop) [Val ptr]
      {{ _, presence_post model runtime receiver kind Propagate p q x n w v }}.
  Proof.
    iIntros (Hv) "#Hdrop (Hp & Hq & %Hlookup & H)".
    set value := (encode_result id None raw).1.
    iAssert (optional_ref owned value (val_of_loc ptr) ∗ runtime mid (pending raw))%I
      with "[H]" as "[Href Hw]".
    { by destruct raw. }
    iApply (wp_wand with "(Hdrop Href Hw)"). iIntros (_) "H".
    iDestruct "H" as (after Hafter) "Hw". iFrame "Hp Hq".
    iExists (presence_result raw),after. iSplit.
    - iPureIntro. apply checked_presence. exists raw,mid. do 2 (split; first done).
      destruct raw as [[y|]|e]; try done. by apply clean.
    - rewrite /int_result /bool_code presence_code. by iFrame.
  Qed.

  (* The C local rc retains the integer returned by the lookup while
     Py_XDECREF runs arbitrary finalization. Missing and exceptional
     outcomes both leave a null pointer in the output slot. *)
  Theorem wp_presence_body kind get drop api :
    fntbl_entry api (checked_body kind get drop) -∗
    optional_spec model runtime receiver owned unicode kind get -∗
    decref_spec runtime owned release drop -∗
    presence_spec model runtime receiver unicode kind Propagate api.
  Proof.
    iIntros "#Hfn #Hget #Hdrop !>" (p q x n w Hvalid) "Hp Hq Hw".
    iApply (wp_presence_path with "Hfn"). iIntros (slot) "Hslot".
    iApply (wp_wand with "(Hget [] Hp Hq Hw Hslot)"); first done.
    iIntros (v) "H". iDestruct "H" as (raw mid ptr Hv) "[Hslot Hresult]".
    iExists ptr, (optional_status raw). iFrame "Hslot". iSplit; first done.
    by iApply (wp_checked_drop _ _ _ _ _ _ _ _ _ _ _ Hv with "Hdrop Hresult").
  Qed.

  (* Use the genuine null-tolerant decrement and count transition.
     release_counts includes the finalizer obligation at count one. *)
  Theorem wp_presence_counted kind get drop dec dealloc test api :
    fntbl_entry api (checked_body kind get drop) -∗
    optional_spec model runtime receiver owned unicode kind get -∗
    fntbl_entry drop (impl_Py_XDECREF dec) -∗
    fntbl_entry dec (impl_Py_DECREF dealloc test) -∗
    fntbl_entry test impl_snakeeyes_immortal_bit -∗
    release_counts runtime owned release dealloc -∗
    presence_spec model runtime receiver unicode kind Propagate api.
  Proof.
    iIntros "#Hapi #Hget #Hx #Hd #Ht #Hrelease".
    iApply (wp_presence_body with "Hapi Hget []").
    by iApply (wp_Py_XDECREF with "Hx Hd Ht Hrelease").
  Qed.
End Presence.
