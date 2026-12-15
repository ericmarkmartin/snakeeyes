From iris.base_logic.lib Require Import ghost_map invariants.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects ObjectTable MethodDef CFunctions FunctionStorage.
From SnakeEyes.Iris Require Import Ownership RootList ArgumentList ObjectTable FunctionStorage.
From SnakeEyes.CAPI Require Import Reference MethodDef.
From SnakeEyes.CPython Require Import Increment ReferenceCounts Retain LinkCounts CFunctionFrame
  CFunctionStorage CFunctionNew.

Section Pointers.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable ptr : Id -> loc.

  Definition optional_pointer (p : loc) (obj : option Id) : Prop :=
    match obj with
    | Some x => p = ptr x ∧ p.2 ≠ 0
    | None => p = NULL_loc
    end.

  Lemma retained_argument p obj :
    live_argument (counted_owned γ ptr) p obj -∗
    ⌜optional_pointer p obj⌝ ∗ list_roots γ (option_list obj).
  Proof.
    destruct obj as [x|]; simpl.
    - iIntros "(%Hnz & %Heq & Hx)". rewrite /list_roots big_sepL_cons big_sepL_nil. by iFrame.
    - iIntros "%Hnull". by rewrite /list_roots big_sepL_nil.
  Qed.

  Context {Fn : Type}.
  Definition pointer_fields a (b : builtin Id Fn) :=
    optional_pointer (arg_self a) (stored_self b) ∧
    optional_pointer (arg_module a) (module_value b) ∧
    optional_pointer (arg_class a) (defining_class b).

  Lemma retained_fields a b :
    method_inputs (counted_owned γ ptr) a b -∗
    ⌜pointer_fields a b⌝ ∗ list_roots γ (references b).
  Proof.
    iIntros "(Hself & Hmodule & Hcls)".
    iDestruct (retained_argument with "Hself") as "[%Hs Hself]".
    iDestruct (retained_argument with "Hmodule") as "[%Hm Hmodule]".
    iDestruct (retained_argument with "Hcls") as "[%Hc Hcls]".
    iSplit; first done.
    have -> : references b =
      option_list (defining_class b) ++ option_list (stored_self b) ++ option_list (module_value b)
      by destruct b as [d [] [] []].
    rewrite !list_roots_app. by iFrame.
  Qed.
End Pointers.

Section Heap.
  Context {Fn E : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_mapG Σ Id (builtin Id Fn)}.
  Local Notation W := (function_world Id Fn).
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable rest : option E -> iProp Σ.
  Variable class_of : builtin Id Fn -> Id.
  Local Notation record := (describe class_of).
  Local Notation receiver := (counted_receiver γ ptr).
  Local Notation edge := (counted_owned γ ptr).

  Definition function_runtime (w : W) err : iProp Σ :=
    (∃ roots, table_store record γ η w roots ∗
      physical_counts ptr (λ _, outside) (table_heap w) roots ∗ rest err)%I.

  Lemma function_arguments : ⊢ argument_counts function_runtime receiver edge.
  Proof.
    iIntros "!>" (p x w err Hnz) "[-> Hx] Hw".
    iDestruct "Hx" as (q d) "Hx".
    iDestruct "Hw" as (roots) "((%Hag & Hstore & Hrows) & Hcounts & Hrest)".
    iDestruct (object_lookup with "Hstore Hx") as %Hx.
    have Hlive : live (table_heap w) x by exists d.
    iDestruct (expose_count _ _ _ _ _ Hlive with "Hcounts") as (n Hpos) "[Hword Hclose]".
    iExists n. iFrame "Hword". iSplit; first done. iIntros "Hword".
    iMod (root_acquire _ _ _ _ Hlive with "Hstore") as "[Hstore Hroot]". iModIntro.
    iSplitL "Hx"; first by iSplit; [done|iExists q, d].
    iSplitL "Hroot"; first by iFrame.
    iExists (roots ⊎ {[+ x +]}). iFrame "Hstore Hrows Hrest". iSplit; first done.
    by iApply "Hclose".
  Qed.

  Lemma split_saturation p :
    low_count p (max_int u32) -∗ low_count p (max_int u32) ∗ low_count p (max_int u32).
  Proof.
    iIntros "(#Hb & %Ha & Hcell)".
    iDestruct "Hcell" as (v q [Hv _]) "[Hleft Hright]".
    iSplitL "Hleft"; iFrame "Hb"; iSplit; try done; iExists v, (q / 2)%Qp;
      iFrame; by iPureIntro; split; [done|left].
  Qed.

  Lemma install_function (w : W) x b :
    table_heap w !! x = None -> outside x = 0%nat ->
    is_class (table_heap w) (class_of b) ->
    function_runtime w None -∗ low_count (ptr x) 1 -∗
    low_count (ptr (class_of b)) (max_int u32) -∗ list_roots γ (references b) ==∗
    ⌜record_valid (table_heap w) (record b)⌝ ∗
    function_runtime (install_row record w x b) None ∗ table_fact record γ η x 1 b ∗ root γ x.
  Proof.
    iIntros (Hfresh Houtside Hclass) "Hw Hnew Hsat Hedges".
    iDestruct "Hw" as (roots) "(Htable & Hcounts & Hrest)".
    iAssert (⌜heap_closed (table_heap w) ∧ (∀ y, y ∈ roots -> live (table_heap w) y) ∧
      list_to_set_disj (references b) ⊆ roots⌝)%I as %(Hclosed & Hroots & Hrefs).
    { iDestruct "Htable" as "(_ & Hstore & _)".
      iDestruct (list_roots_included with "Hstore Hedges") as %Hrefs.
      iDestruct "Hstore" as "(%Hclosed & %Hroots & _)". done. }
    iPoseProof (link_counts ptr outside _ _ x (class_of b) (references b)
      Hclosed Hroots Hfresh Houtside Hrefs Hclass with "Hcounts Hnew Hsat") as "Hcounts".
    iMod (allocate_linked record γ η w roots x b (class_of b) (references b) (references b)
      eq_refl (covers_self _) Hfresh Hclass with "Htable Hedges")
      as "(%Hvalid & (%Hag & Hstore & Hrows) & Hfact & Hroot & Hedges)".
    iMod (release_list_roots with "Hstore Hedges") as "Hstore".
    iModIntro. iFrame "Hfact Hroot". iSplit; first done.
    iExists (roots_after_link roots x (references b)).
    have Heq : (roots ⊎ {[+ x +]}) ∖ list_to_set_disj (references b) =
      roots_after_link roots x (references b) by rewrite /roots_after_link; multiset_solver.
    iEval (rewrite Heq) in "Hstore".
    iFrame "Hstore Hrows Hrest". iSplit; first done. done.
  Qed.

  Variable header : loc -> iProp Σ.
  Variable N : namespace.
  Variable address : Fn -> loc.
  Variable code : method_def Fn -> iProp Σ.

  (* The GC supplies a fresh identity and an initial root count. The
     class share witnesses the immortal static type and its address. *)
  Definition tracked_function e (w : W) c p : iProp Σ :=
    (∃ x t, ⌜p = ptr x ∧ table_heap w !! x = None ∧ outside x = 0%nat ∧
        ptr t = allocation_type e c ∧ is_class (table_heap w) t ∧
        (∀ b, method_check b = Accepted c -> class_of b = t)⌝ ∗
      low_count p 1 ∗ low_count (ptr t) (max_int u32) ∗ header p)%I.

  Definition function_ownership e p x : iProp Σ :=
    (edge p x ∗ header p ∗ ∃ a b c, table_fact record γ η x 1 b ∗
      ⌜method_check b = Accepted c ∧ ptr (class_of b) = allocation_type e c ∧
        pointer_fields ptr a b⌝ ∗
      low_count (allocation_type e c) (max_int u32) ∗
      method_entry N address code (arg_def a) (definition b) ∗ initialized_method e c p a)%I.

  Variable no_memory : W -> E -> W -> Prop.
  Variable invalid : method_def Fn -> invalid_method -> W -> E -> W -> Prop.
  Variable wrong : Id -> W -> E -> W -> Prop.
  Local Notation model := (implementation class_of no_memory invalid wrong).

  Theorem function_publication e :
    ⊢ publish_builtin model function_runtime edge (tracked_function e) N address code
       (function_ownership e) e.
  Proof.
    iIntros "!>" (a b c p w Hcheck _) "#Hentry Htracked Hobject Hedges Hw".
    iDestruct "Htracked" as (x t (-> & Hfresh & Houtside & Htype & Hclass & Hcls))
      "(Hcount & Hsat & Hheader)".
    specialize (Hcls b Hcheck). subst t.
    iDestruct (retained_fields with "Hedges") as "[%Hptr Hroots]".
    iDestruct (split_saturation with "Hsat") as "[Hsat Hshare]".
    iEval (rewrite Htype) in "Hshare".
    iMod (install_function w x b Hfresh Houtside Hclass with "Hw Hcount Hsat Hroots")
      as "(%Hvalid & Hw & Hfact & Hroot)".
    iModIntro. iExists x, (install_row record w x b). iFrame "Hw". iSplit.
    - iPureIntro. split; first done. simpl. by rewrite lookup_insert_eq.
    - iFrame "Hheader Hroot". iSplit; first done. iExists a, b, c.
      by iFrame "Hfact Hentry Hobject Hshare".
  Qed.
End Heap.
