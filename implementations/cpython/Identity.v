From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Constants.
From SnakeEyes.CAPI Require Import Unary Binary Reference Constants.
From SnakeEyes.Examples.Constants Require Import Code Proof.
From SnakeEyes.CPython Require Import IdentityCode.

(* Caesium compares the numeric addresses of valid object pointers.
   Address reuse after an object's lifetime is allowed. *)
Definition separate_addresses {W O} (live : W -> O -> Prop) (address : W -> O -> loc) :=
  forall w x y, live w x -> live w y -> (address w x).2 = (address w y).2 -> x = y.

Section Objects.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  (* The runtime witnesses both provenance and allocation liveness. This
     requirement concerns only the memory, not the implementation of Py_Is. *)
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
    separate_addresses live address ->
    live_allocations -∗ fntbl_entry api impl_Py_Is -∗
    identity_spec runtime live address api.
  Proof.
    iIntros (Hseparate) "#Hmem #Hfn !>". iIntros (p q x y w err Hx Hy) "Hw".
    destruct Hx as (Hx & Hp & _). destruct Hy as (Hy & Hq & _).
    rewrite val_to_of_loc in Hp. rewrite val_to_of_loc in Hq. injection Hp as ->. injection Hq as ->.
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
      iSplit. { iApply (live_alive w err x Hx with "Hmem Hw"). }
      iSplit. { iApply (live_alive w err y Hy with "Hmem Hw"). }
      iNext. iApply wps_return.
      iSplitL "Ha". { iExists (val_of_loc (address w x)). iFrame. eauto using val_of_loc_n_length. }
      iSplitL "Hb". { iExists (val_of_loc (address w y)). iFrame. eauto using val_of_loc_n_length. }
      iFrame "Hw". iPureIntro. eexists. split; [apply i2v_bool_Some|].
      unfold identity. case_bool_decide as Heq.
      + left. split; [eapply Hseparate; eassumption|done].
      + right. split; [by intros ->|done].
  Qed.

  Corollary wp_linked_identity client api :
    separate_addresses live address ->
    live_allocations -∗ fntbl_entry api impl_Py_Is -∗ fntbl_entry client (impl_client_is api) -∗
    identity_spec runtime live address client.
  Proof.
    iIntros (Hseparate) "Hmem Hfn Hclient".
    iApply (wp_identity with "Hclient"). iApply (wp_Py_Is api Hseparate with "Hmem Hfn").
  Qed.
End Objects.
