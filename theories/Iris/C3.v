From Stdlib Require Import ZArith.
From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Attributes C3 ClassOrder.
From SnakeEyes.Iris Require Import Ownership Allocation RootList Attributes.

Section Classes.
  Context `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Implicit Types (h : object_heap Id) (roots : gmultiset Id) (table : Id -> list Id)
    (c x : Id) (d : object_record Id) (bases order : list Id).

  (* The record is fully prepared and all its edges refer to existing
     objects. Publish one class with the chosen direct bases and order. *)
  Lemma publish_class_record h roots table c d bases order :
    h !! c = None -> kind d = ClassBases bases -> record_valid h d ->
    parent_orders h table bases -> c3_tail table bases = Some order ->
    let after := <[c := Some d]> h in
    object_store γ h roots ==∗
      object_store γ after (roots ⊎ {[+ c +]}) ∗ root γ c ∗ object_fact γ c 1 d ∗
        ⌜default_order after (install_order table c order) c bases⌝.
  Proof.
    iIntros (Hfresh Hkind Hvalid Hparents Hmerge after) "Hs".
    iMod (object_allocate _ _ _ c d Hfresh with "Hs") as "[Hs Hd]".
    { eapply record_valid_mono; [apply live_insert| |exact Hvalid].
      intros b Hb. by apply old_class_insert. }
    iDestruct (object_lookup with "Hs Hd") as %Hc.
    iMod (root_acquire _ _ _ c with "Hs") as "[$ $]"; first by eexists.
    iModIntro. iFrame. iPureIntro. by apply compute_fresh_class.
  Qed.

  Lemma publish_class h roots table c meta bases order :
    h !! c = None -> is_class h meta ->
    parent_orders h table bases -> c3_tail table bases = Some order ->
    let d := initial_record meta (ClassBases bases) in
    let after := <[c := Some d]> h in
    object_store γ h roots ==∗
      object_store γ after (roots ⊎ {[+ c +]}) ∗ root γ c ∗ object_fact γ c 1 d ∗
        ⌜default_order after (install_order table c order) c bases⌝.
  Proof.
    intros Hfresh Hmeta Hparents Hmerge d after.
    apply publish_class_record; try done. apply initial_record_valid; first done.
    intros b Hb. by eapply base_is_class.
  Qed.

  Lemma class_kind_fact h roots c q d bases :
    kind d = ClassBases bases ->
    object_store γ h roots -∗ object_fact γ c q d -∗ ⌜is_class h c⌝.
  Proof.
    iIntros (Hkind) "Hs Hc". iDestruct (object_lookup with "Hs Hc") as %Hc.
    iPureIntro. by exists d, bases.
  Qed.

  (* Retain the order's members if they must survive an arbitrary call.
     The roots alone cannot justify a fresh lookup in a changed world. *)
  Lemma retain_class_order h roots table c bases :
    default_order h table c bases -> object_store γ h roots ==∗
    object_store γ h (roots ⊎ list_to_set_disj (c :: table c)) ∗ list_roots γ (c :: table c).
  Proof.
    intros Horder. apply acquire_list_roots. apply Forall_forall. intros b Hb.
    have Hclasses := order_classes Horder. apply live_class.
    by apply Forall_forall with (x:=b) in Hclasses.
  Qed.

  Lemma root_c3_method h roots table c bases x d q before b after key value :
    default_order h table c bases -> class_id d = c ->
    c3_tail table bases = Some (before ++ b :: after) ->
    Forall (λ y, field_at h y key = None) (c :: before) ->
    field_at h b key = Some value ->
    object_store γ h roots -∗ object_fact γ x q d ==∗
    object_store γ h (roots ⊎ {[+ value +]}) ∗ object_fact γ x q d ∗ root γ value ∗
      ⌜class_field h table x key = Some value⌝.
  Proof.
    iIntros (Horder Hclass Hmerge Hprefix Hfield) "Hs Hd".
    iDestruct (object_lookup with "Hs Hd") as %Hx.
    have Hread := c3_inherited_field _ _ _ _ _ _ _ _ _ _ _ Horder Hx Hclass Hmerge Hprefix Hfield.
    iMod (root_special_method _ _ _ _ _ _ _ Hread with "Hs") as "[$ $]".
    by iFrame.
  Qed.
End Classes.

(* A diamond with parents 1 and 2 and common ancestor 0. The left
   parent inherits f from 0. The right parent defines f itself.
   Looking up f on an instance of 3 must reach 2 before revisiting 0. *)
Example diamond_method `{!objectsG Σ nat} :
  ⊢ |==> ∃ γ h roots table, object_store γ h roots ∗ root γ 4 ∗ root γ 1 ∗
    ⌜default_order h table 3 [1;2] ∧ table 3 = [1;2;0] ∧
      first_field h [1;0] [102%Z] = Some 0 ∧ class_field h table 4 [102%Z] = Some 1⌝.
Proof.
  set (base := λ _ : nat, ([] : list nat)).
  set (left := install_order base 1 [0]).
  set (both := install_order left 2 [0]).
  set (table := install_order both 3 [1;2;0]).
  iMod (new_interpreter_class 0) as (γ) "[Hs Hzero]".
  iDestruct (initial_class_fact with "Hs Hzero") as %Hcls.
  iMod (object_put_attribute _ _ _ 0 _ [102%Z] 0 with "Hs Hzero") as "[Hs Hzero]";
    first by apply live_class.
  iDestruct (class_kind_fact _ _ _ _ _ _ [] with "Hs Hzero") as %Hclass; first done.
  iMod (publish_class γ _ _ base 1 0 [0] [0] with "Hs") as "(Hs & Hr1 & H1 & _)";
    [done|done| |done|].
  { intros b Hb. apply list_elem_of_singleton in Hb as ->. constructor; [done|constructor]. }
  iDestruct (class_kind_fact _ _ _ _ _ _ [] with "Hs Hzero") as %Hclass'; first done.
  iMod (publish_class γ _ _ left 2 0 [0] [0] with "Hs") as "(Hs & Hr2 & H2 & _)";
    [done|done| |done|].
  { intros b Hb. apply list_elem_of_singleton in Hb as ->. constructor; [done|constructor]. }
  iDestruct (root_live with "Hs Hr1") as %Hlive.
  iMod (object_put_attribute _ _ _ 2 _ [102%Z] 1 with "Hs H2") as "[Hs H2]"; first done.
  iDestruct (class_kind_fact _ _ _ _ _ _ [] with "Hs Hzero") as %Hbase; first done.
  iDestruct (initial_class_fact with "Hs H1") as %Hleft.
  iDestruct (class_kind_fact _ _ _ _ _ _ [0] with "Hs H2") as %Hright; first done.
  iMod (publish_class γ _ _ both 3 0 [1;2] [1;2;0] with "Hs") as "(Hs & Hr3 & H3 & %Horder)";
    [done|done| |done|].
  { intros b Hb. rewrite elem_of_cons list_elem_of_singleton in Hb. destruct Hb as [-> | ->].
    all: constructor; first done.
    all: constructor; [done|constructor]. }
  iDestruct (initial_class_fact with "Hs H3") as %Hchild.
  iMod (allocate_initialized _ _ _ 4 3 Ordinary with "Hs") as "[Hs Hinstance]"; [done|done|done|].
  iDestruct (object_lookup with "Hs Hinstance") as %Hinstance.
  iMod (root_acquire _ _ _ 4 with "Hs") as "[Hs Hr4]"; first by eexists.
  iMod (root_release with "Hs Hr1") as "Hs".
  iMod (root_release with "Hs Hr2") as "Hs".
  iMod (root_release with "Hs Hr3") as "Hs".
  iMod (root_c3_method γ _ _ table 3 [1;2] 4 _ 1 [1] 2 [0] [102%Z] 1
    with "Hs Hinstance") as "(Hs & Hinstance & Htarget & %Hfield)".
  { by apply insert_preserves_order. }
  { done. }
  { done. }
  { constructor; first done. constructor; [done|constructor]. }
  { done. }
  iModIntro. iExists γ, _, _, table. iFrame "Hs Hr4 Htarget".
  iPureIntro. split; [by apply insert_preserves_order|done].
Qed.
