From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Memory Objects ObjectInit.
From SnakeEyes.Iris Require Import Contract Memory Ownership.
Local Open Scope Z_scope.

(* A freshly initialized plain instance has one outgoing class edge and
   one root for the caller. Payload permissions are separate. *)
Section Graph.
  Context `{Countable Id, !objectsG Σ Id}.

  Definition bare_instance (cls : Id) := ObjectRecord cls Ordinary ∅ [].

  Lemma install_instance γ h roots x cls :
    h !! x = None -> is_class h cls ->
    object_store γ h roots ==∗
    object_store γ (<[x := Some (bare_instance cls)]> h) (roots ⊎ {[+x+]}) ∗
    object_fact γ x 1 (bare_instance cls) ∗ root γ x.
  Proof.
    iIntros (Hfresh Hcls) "Hstore".
    have Hvalid : record_valid (<[x := Some (bare_instance cls)]> h) (bare_instance cls).
    { have Hclass : is_class (<[x := Some (bare_instance cls)]> h) cls.
      { destruct Hcls as (d & bases & Hd & Hk). exists d, bases. split; last done.
        unfold object_at in *. rewrite lookup_insert_ne; first done. congruence. }
      split; intros y Hy.
      - unfold strong_edge, class_edge, bare_instance in Hy. simpl in Hy.
        setoid_rewrite lookup_empty in Hy. rewrite elem_of_nil in Hy.
        apply live_class. naive_solver.
      - unfold class_edge, bare_instance in Hy. simpl in Hy. naive_solver. }
    iMod (object_allocate _ _ _ _ _ Hfresh Hvalid with "Hstore") as "[Hstore Hfact]".
    iMod (root_acquire _ _ _ x with "Hstore") as "[$ $]".
    { exists (bare_instance cls). by rewrite /object_at lookup_insert_eq. }
    by iFrame.
  Qed.
End Graph.

Section Initialization.
  Context {Σ : gFunctors} {W O E H B V N : Type}.
  Variable t : target.
  Variable m : init_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable null : H.
  (* This resource includes the initial strong reference. In particular
     a header alone need not qualify as a public receiver. *)
  Variable fresh : H -> O -> O -> instance_layout -> option Z -> list B -> iProp Σ.
  Variable zero : B.
  Variable block : allocation_domain -> H -> list B -> iProp Σ.
  Variable denotes : V -> H -> Prop.
  Variable count : N -> option Z -> Prop.

  Definition storage p l n (old : option (list B)) : iProp Σ :=
    match old with
    | Some data => (⌜p ≠ null ∧ raw_extent l n <= Z.of_nat (length data)⌝ ∗
                    block ObjectDomain p data)%I
    | None => ⌜p = null⌝%I
    end.

  Definition payload n (data : list B) := skipn (Z.to_nat (header t n)) data.

  Definition init_post h cls w p l n (old : option (list B)) q : iProp Σ :=
    (receiver h cls ∗ ⌜q = p⌝ ∗
     match old with
     | Some data => ∃ x after, ⌜p ≠ null ∧ installed m cls n w x after⌝ ∗
          fresh p x cls l n (payload n data) ∗ runtime after None
     | None => ∃ e after, ⌜p = null ∧ no_memory m w e after⌝ ∗ runtime after (Some e)
     end)%I.

  Lemma init_transition h cls w p l n old q :
    init_post h cls w p l n old q -∗
    ⌜q = p ∧ ∃ out after, initialize_block m cls n (bool_decide (is_Some old)) w out after⌝.
  Proof.
    iIntros "(_ & -> & H)". destruct old as [data|].
    - iDestruct "H" as (x after [_ Hstep]) "_". iPureIntro. split; first done.
      exists (Returned x), after. by rewrite bool_decide_true; last by exists data.
    - iDestruct "H" as (e after [_ Hstep]) "_". iPureIntro. split; first done.
      exists (Raised e), after. by rewrite bool_decide_false; last by intros [? ?].
  Qed.

  Definition init_spec (entry : binding Σ (V * H * N) H) :=
    (□ ∀ v h i p cls w l n old, ⌜denotes v p⌝ -∗ ⌜count i n⌝ -∗
       ⌜layout_at m w cls l ∧ raw_ok m w cls ∧ plain_fits t l n⌝ -∗
       receiver h cls -∗ storage p l n old -∗ runtime w None -∗
       run entry (v,h,i) (init_post h cls w p l n old))%I.

  Definition allocated h cls w l n q : iProp Σ :=
    (receiver h cls ∗
     ((∃ e after, ⌜q = null ∧ no_memory m w e after⌝ ∗ runtime after (Some e)) ∨
      ∃ x data after, ⌜q ≠ null ∧ installed m cls n w x after ∧
        Z.of_nat (length data) = raw_extent l n⌝ ∗
        fresh q x cls l n (payload n data) ∗ runtime after None))%I.

  Lemma after_malloc entry v h i p cls w l n :
    denotes v p -> count i n ->
    layout_at m w cls l ∧ raw_ok m w cls ∧ plain_fits t l n ->
    init_spec entry -∗ receiver h cls -∗ runtime w None -∗
    alloc_post null zero (size_limit t) block ObjectDomain
      (Uninitialized (raw_extent l n)) p -∗
    run entry (v,h,i) (allocated h cls w l n).
  Proof.
    iIntros (Hp Hi Htype) "#Hinit Hh Hw [Hnull|Hblock]".
    - iPoseProof ("Hinit" $! v h i p cls w l n None with "[//] [//] [//] Hh Hnull Hw")
        as "Hstart".
      iApply (run_wand with "Hstart"). iIntros (q) "[$ [-> Hfail]]". by iLeft.
    - iDestruct "Hblock" as (data [Hnz [_ [Hlen _]]]) "Hblock".
      simpl in Hlen.
      iPoseProof ("Hinit" $! v h i p cls w l n (Some data)
        with "[//] [//] [//] Hh [Hblock] Hw") as "Hstart".
      { simpl. iFrame. iPureIntro. split; [done|lia]. }
      iApply (run_wand with "Hstart"). iIntros (q) "[$ [-> Hpost]]".
      iDestruct "Hpost" as (x after [_ Hstep]) "[Hfresh Hw]".
      iRight. iExists x, data, after. iFrame. done.
  Qed.

  Variable index : N -> Z -> Prop.

  Definition cleared l n :=
    payload (shape l n) (replicate (Z.to_nat (body t l n)) zero).

  Definition alloc_postcondition h cls w l n q : iProp Σ :=
    (receiver h cls ∗ ∃ out after, ⌜generic_alloc m cls l n w out after⌝ ∗
       runtime after (pending_error out) ∗
       match out with
       | Returned x => ⌜q ≠ null⌝ ∗ fresh q x cls l (shape l n) (cleared l n)
       | Raised _ => ⌜q = null⌝
       end)%I.

  Definition generic_alloc_spec (entry : binding Σ (H * N) H) :=
    (□ ∀ h i cls w l n, ⌜index i n⌝ -∗ ⌜layout_at m w cls l ∧ generic_fits t l n⌝ -∗
      receiver h cls -∗ runtime w None -∗
      run entry (h,i) (alloc_postcondition h cls w l n))%I.

  Variable owned : H -> O -> iProp Σ.

  Definition new_post h cls w l q : iProp Σ :=
    if default_allocator m w cls then alloc_postcondition h cls w l 0 q else
    (receiver h cls ∗ ∃ out after, ⌜generic_new m cls l w out after⌝ ∗
       runtime after (pending_error out) ∗
       match out with
       | Returned x => ⌜q ≠ null⌝ ∗ owned q x
       | Raised _ => ⌜q = null⌝
       end)%I.

  Definition generic_new_spec (entry : binding Σ (H * H * H) H) :=
    (□ ∀ h args kw cls w l, ⌜layout_at m w cls l ∧ generic_fits t l 0⌝ -∗
      receiver h cls -∗ runtime w None -∗ run entry (h,args,kw) (new_post h cls w l))%I.

  Lemma run_new_default entry h args kw cls w l :
    layout_at m w cls l ∧ generic_fits t l 0 -> default_allocator m w cls = true ->
    generic_new_spec entry -∗ receiver h cls -∗ runtime w None -∗
    run entry (h,args,kw) (alloc_postcondition h cls w l 0).
  Proof.
    iIntros (Hok Hslot) "#Hnew Hh Hw".
    iPoseProof ("Hnew" $! h args kw cls w l with "[//] Hh Hw") as "Hcall".
    iEval (rewrite /new_post Hslot) in "Hcall". done.
  Qed.
End Initialization.
