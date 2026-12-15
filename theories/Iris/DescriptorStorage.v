From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects ObjectTable Names DescriptorDefs
  Descriptors DescriptorStorage.
From SnakeEyes.Iris Require Import Ownership RootList ArgumentList ObjectTable.

Section Storage.
  Context {Fn C E : Type} `{Countable Id, !objectsG Σ Id,
    !ghost_mapG Σ Id (payload Id Fn C)}.
  Local Notation Data := (payload Id Fn C).
  Local Notation W := (table_world Id Data).
  Variable class_of : Data -> Id.
  Variable m : descriptor_model W Id Fn C E.
  Local Notation record := (describe class_of).
  Local Notation store := (table_store record).
  Local Notation fact := (table_fact record).

  (* At the publication point the class is borrowed, but the interned
     name is a temporary strong reference. Transfer it into the new
     object's edges and return just the class and descriptor roots. *)
  Lemma publish_descriptor γ η u v w roots cls d name x :
    let row := Declared (Descriptor cls name d) in
    publication class_of m -> validate d = None ->
    reserve m cls d u (Returned x) v ->
    decode_name (names m) Intern (declaration_name d) v (Returned name) w ->
    table_heap w !! x = None -> is_class (table_heap w) (class_of row) ->
    store γ η w (roots ⊎ {[+ name +]}) -∗ root γ cls -∗ root γ name ==∗
    ∃ after, ⌜create m cls d u (Returned x) after⌝ ∗
      store γ η after (roots ⊎ {[+ x +]}) ∗ fact γ η x 1 row ∗ root γ x ∗ root γ cls.
  Proof.
    iIntros (row Hpub Hval Hres Hdec Hfresh Hclass) "Hs Hcls Hname".
    iMod (allocate_linked record γ η w _ x row _ _ [cls;name] eq_refl (covers_self _)
      Hfresh Hclass with "Hs [Hcls Hname]") as "(%Hvalid & Hs & Hrow & Hx & Hloan)".
    { rewrite /list_roots /=. by iFrame. }
    rewrite !list_roots_cons. iDestruct "Hloan" as "(Hcls & Hname & _)".
    iDestruct "Hs" as "(%Hagree & Hs & Hmap)".
    iMod (root_release with "Hs Hname") as "Hs".
    replace ((roots ⊎ {[+ name +]} ⊎ {[+ x +]}) ∖ {[+ name +]}) with
      (roots ⊎ {[+ x +]}) by multiset_solver.
    iModIntro. iExists (install_row record w x row). iFrame "Hrow Hx Hcls".
    iSplit; last by rewrite /table_store; iFrame.
    iPureIntro. eapply installed_descriptor; [exact Hpub|done|exact Hres|exact Hdec|done].
  Qed.

  Lemma allocate_wrapper γ η w roots x obj y loans :
    let row := Wrapper (Fn:=Fn) (C:=C) x obj in
    wrapping class_of m -> wrapper_input m w x obj -> covers loans [x; obj] ->
    table_heap w !! y = None -> is_class (table_heap w) (class_of row) ->
    store γ η w roots -∗ list_roots γ loans ==∗
    ∃ after, ⌜new_wrapper m x obj w (Returned y) after⌝ ∗
      store γ η after (roots ⊎ {[+ y +]}) ∗ fact γ η y 1 row ∗ root γ y ∗ list_roots γ loans.
  Proof.
    iIntros (row Hwrap Hok Hcover Hfresh Hclass) "Hs Hl".
    iMod (allocate_linked record γ η w _ y row _ _ loans eq_refl Hcover Hfresh Hclass
      with "Hs Hl") as "(%Hvalid & Hs & Hrow & Hy & Hl)".
    iModIntro. iExists _. iFrame. iPureIntro.
    eapply installed_wrapper; [exact Hwrap|done|done].
  Qed.

  Lemma retain_edge γ η w roots x q row y :
    y ∈ edges row ->
    store γ η w roots -∗ fact γ η x q row ==∗
    store γ η w (roots ⊎ {[+ y +]}) ∗ fact γ η x q row ∗ root γ y.
  Proof.
    iIntros (Hy) "Hs Hrow". iApply (root_edge with "Hs Hrow").
    by right; right; left.
  Qed.
End Storage.
