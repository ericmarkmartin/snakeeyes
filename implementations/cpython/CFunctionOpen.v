From iris.base_logic.lib Require Import ghost_map invariants.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects ObjectTable MethodDef CFunctions FunctionStorage.
From SnakeEyes.Iris Require Import Ownership ObjectTable.
From SnakeEyes.CAPI Require Import Unary MethodDef.
From SnakeEyes.CPython Require Import Fields SizeDispatch Increment ReferenceCounts CFunctionCheck CFunctionFields
  CFunctionView CFunctionFrame CFunctionStorage CFunctionHeap.

Section Representation.
  Context {Fn E : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_mapG Σ Id (builtin Id Fn)}.
  Local Notation W := (function_world Id Fn).
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable rest : option E -> iProp Σ.
  Variable class_of : builtin Id Fn -> Id.
  Variable header : loc -> iProp Σ.
  Variable N : namespace.
  Variable address : Fn -> loc.
  Variable code : method_def Fn -> iProp Σ.
  Local Notation record := (describe class_of).
  Local Notation runtime := (function_runtime γ η ptr outside rest class_of).
  Local Notation owned := (function_ownership γ η ptr class_of header N address code).
  Local Notation resolve := (λ _ : W, ptr).
  Local Notation resident := (λ w : W, live (table_heap w)).
  Local Notation view := (inspected N address code resident resolve).

  (* The getter view only reads a subset of the object. Keep the GC
     data, unobserved fields and exact table entry alongside that view. *)
  Definition function_remainder e p x b : iProp Σ :=
    (counted_owned γ ptr p x ∗ header p ∗ table_fact record γ η x 1 b ∗
     ∃ a c, ⌜method_check b = Accepted c ∧ pointer_fields ptr a b⌝ ∗
       temporary (p +ₗ 32) (Some (arg_module a)) ∗ temporary (p +ₗ 40) (Some NULL_loc) ∗
       temporary (p +ₗ 48) (Some (vector_entry e c)) ∗ class_field c p (Some (arg_class a)) ∗
       (if static_method (flags b) then temporary (p +ₗ 24) (Some (arg_self a)) else True))%I.

  Lemma ordinary_type_view e env c p :
    c ≠ DefiningClass -> ordinary_type e = getter_base env ->
    object_type p (allocation_type e c) -∗ low_count (allocation_type e c) (max_int u32) -∗
    getter_type_view env p true.
  Proof.
    intros Hc Hbase. have -> : allocation_type e c = getter_base env by destruct c.
    iIntros "Htype (#Hb & _ & Hcell)". iDestruct "Hcell" as (v q [Hv _]) "Hcell".
    iApply (exact_getter_type with "Htype [] [Hcell]").
    - iApply (loc_in_bounds_shorten with "Hb"). lia.
    - have Hlow : low_word (getter_base env) = getter_base env
        by rewrite /low_word offset_loc_0 /GetMemberLoc /= shift_loc_0.
      iEval (rewrite Hlow) in "Hcell". iApply (heap_mapsto_alive with "Hcell").
      by rewrite (val_to_Z_length _ _ _ Hv).
  Qed.

  (* The exact class and its saturated count stay available while
     the caller dispatches through the vectorcall word repeatedly. *)
  Definition callable_function e c p x b (w : W) : iProp Σ :=
    (⌜convention_of (flags b) = Some c ∧ c ≠ DefiningClass⌝ ∗
      function_remainder e p x b ∗ object_type p (allocation_type e c) ∗
      low_count (allocation_type e c) (max_int u32) ∗
      builtin_fields N address code resident resolve p w b)%I.

  Lemma open_callable_function e (w : W) p x b :
    rows w !! x = Some b -> convention_of (flags b) ≠ Some DefiningClass ->
    owned e p x -∗ runtime w None -∗
    (∃ c, callable_function e c p x b w) ∗ runtime w None.
  Proof.
    iIntros (Hrow Hordinary) "(Hedge & Hheader & Hobj) Hw".
    iDestruct "Hobj" as (a b' c) "(Hfact & %Hdata & Hshare & #Hentry & Hobj)".
    destruct Hdata as (Hcheck & Htype & Hptr).
    iDestruct "Hw" as (roots) "(Htable & Hcounts & Hrest)".
    iDestruct (table_lookup with "Htable Hfact") as %[Hrow' Hat].
    have Hsame : b' = b by congruence. subst b'.
    have Hc : c ≠ DefiningClass.
    { intros ->. apply Hordinary. by apply (class_required _ _ _ Hcheck). }
    iAssert (⌜heap_closed (table_heap w)⌝)%I as %Hclosed.
    { iDestruct "Htable" as "(_ & [$ _] & _)". }
    iAssert (runtime w None) with "[Htable Hcounts Hrest]" as "$"; first by iExists roots; iFrame.
    iDestruct "Hobj" as "(_ & Htype & (#Hb & [%Hml Hml] & Hself & Hmodule & Hweak & Hvec) & Hclass)".
    iAssert (method_pointer p (arg_def a)) with "[Hml]" as "Hml".
    { iFrame "Hb". iSplit; first done. by iExists 1%Qp. }
    have Hlive : ∀ s, exposed_self b = Some s -> live (table_heap w) s ∧ (ptr s).2 ≠ 0.
    { intros s Hself. split; first by apply (borrowed_self _ x (class_of b) b _ Hclosed Hat).
      destruct Hptr as [Hptr _]. rewrite /exposed_self in Hself.
      destruct (static_method _); first discriminate.
      rewrite Hself /optional_pointer in Hptr. by destruct Hptr as [-> Hnz]. }
    iAssert (visible_self p (definition b) (stored_location resolve w b) ∗
      (if static_method (flags b) then temporary (p +ₗ 24) (Some (arg_self a)) else True))%I
      with "[Hself]" as "[Hvisible Hhidden]".
    { rewrite /visible_self /flags. destruct (static_method _); first by iFrame.
      iSplit; last done. iDestruct "Hself" as "[%Hs Hs]".
      have Hloc : stored_location resolve w b = arg_self a.
      { destruct Hptr as [Hptr _]. rewrite /stored_location.
        destruct (stored_self b) as [y|]; [by destruct Hptr as [-> _]|by rewrite Hptr]. }
      rewrite Hloc. iFrame "Hb". iSplit; first done. by iExists 1%Qp. }
    iExists c. iSplit; first by iPureIntro; split; [apply (class_required _ _ _ Hcheck)|].
    iSplitL "Hedge Hheader Hfact Hmodule Hweak Hvec Hclass Hhidden".
    - by iFrame.
    - iFrame "Htype Hshare". iExists (arg_def a). by iFrame "Hentry Hml Hvisible".
  Qed.

  Lemma callable_getter_view e env c p x b w :
    ordinary_type e = getter_base env ->
    callable_function e c p x b w -∗ function_remainder e p x b ∗ view env p w (Some b).
  Proof.
    iIntros (Hbase) "(%Hkind & $ & Htype & Hshare & Hfields)".
    iFrame "Hfields". by iApply (ordinary_type_view _ _ _ _ (proj2 Hkind) Hbase
      with "Htype Hshare").
  Qed.

  Lemma open_ordinary_function e env (w : W) p x b :
    rows w !! x = Some b -> convention_of (flags b) ≠ Some DefiningClass ->
    ordinary_type e = getter_base env ->
    owned e p x -∗ runtime w None -∗
    function_remainder e p x b ∗ view env p w (Some b) ∗ runtime w None.
  Proof.
    iIntros (Hrow Hordinary Hbase) "Howned Hw".
    iDestruct (open_callable_function _ _ _ _ _ Hrow Hordinary with "Howned Hw")
      as "[(%c & Hcall) $]".
    by iDestruct (callable_getter_view _ _ _ _ _ _ _ Hbase with "Hcall") as "[$ $]".
  Qed.

  Lemma wp_ordinary_getter e env k api helper (w : W) p x b :
    rows w !! x = Some b -> convention_of (flags b) ≠ Some DefiningClass ->
    ordinary_type e = getter_base env ->
    fntbl_entry api (getter_body k env helper) -∗ check_code env -∗
    fntbl_entry helper (getter_inline k) -∗ owned e p x -∗ runtime w None -∗
    WP call_ptr api p {{ v, ⌜getter_value address resident resolve k w b v⌝ ∗
      function_remainder e p x b ∗ view env p w (Some b) ∗ runtime w None }}.
  Proof.
    iIntros (Hrow Hordinary Hbase) "Hapi Hcheck Hhelper Howned Hw".
    iDestruct (open_ordinary_function _ _ _ _ _ _ Hrow Hordinary Hbase
      with "Howned Hw") as "(Hkeep & Hview & Hw)".
    iPoseProof (wp_known_builtin with "Hapi Hcheck Hhelper Hview") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[$ $]". by iFrame.
  Qed.
End Representation.
