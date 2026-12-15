From iris.base_logic.lib Require Import ghost_map invariants.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects ObjectTable MethodDef CFunctions FunctionStorage.
From SnakeEyes.Iris Require Import Ownership ObjectTable.
From SnakeEyes.CPython Require Import Probe ReferenceCounts CountedIdentity CFunctionFrame
  CFunctionStorage CFunctionHeap CFunctionOpen CheckCall VectorFields VectorBuiltin.

Section Function.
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
  Local Notation runtime := (function_runtime γ η ptr outside rest class_of).
  Local Notation owned := (function_ownership γ η ptr class_of header N address code).

  Lemma function_result_live :
    ⊢ check_live runtime (counted_owned γ ptr).
  Proof.
    iIntros "!>" (p x w) "[-> Hroot] Hw".
    iDestruct "Hw" as (roots) "((_ & Hstore & _) & Hcounts & _)".
    iDestruct (root_live with "Hstore Hroot") as %Hlive.
    by iDestruct (counted_alive _ _ _ _ _ Hlive with "Hcounts") as "[$ _]".
  Qed.

  (* The table row determines the calling convention. The constructor's
     stored word supplies the pointer read by the inline dispatcher.
     Returning the loan restores the same owned function. *)
  Lemma owned_vector_fields e p x b c target bits w :
    rows w !! x = Some b -> convention_of (flags b) = Some c ->
    vector_entry e c = pointer target ->
    owned e p x -∗ builtin_vector_class e c bits -∗ runtime w None -∗
    vector_fields p target (builtin_vector_info e c bits) ∗ runtime w None ∗
    (vector_fields p target (builtin_vector_info e c bits) -∗
      owned e p x ∗ builtin_vector_class e c bits).
  Proof.
    iIntros (Hrow Hkind Htarget) "(Hedge & Hheader & Hobj) Hclass Hw".
    iDestruct "Hobj" as (a b' c') "(Hfact & %Hdata & Hshare & Hentry & Hobj)".
    iAssert (⌜rows w !! x = Some b'⌝)%I as %Hrow'.
    { iDestruct "Hw" as (roots) "(Htable & _)".
      by iDestruct (table_lookup with "Htable Hfact") as %[Hrow' _]. }
    have Hsame : b' = b by congruence. subst b'.
    have Hc := proj1 (class_required _ _ _ (proj1 Hdata)).
    rewrite /flags in Hkind. have Hkind' : c' = c by congruence. subst c'.
    iDestruct (initialized_vector_fields _ _ _ _ _ _ Htarget with "Hobj Hclass")
      as "[$ Hrestore]". iFrame "Hw".
    iIntros "Hfields". iDestruct ("Hrestore" with "Hfields") as "[Hobj $]".
    iFrame "Hedge Hheader". iExists a, b, c. by iFrame.
  Qed.

  Local Notation ready := (callable_function γ η ptr class_of header N address code).

  Lemma callable_vector_fields e c p x b w target bits :
    vector_entry e c = pointer target ->
    ready e c p x b w -∗ builtin_vector_class e c bits -∗
    vector_fields p target (builtin_vector_info e c bits) ∗
    (vector_fields p target (builtin_vector_info e c bits) -∗
      ready e c p x b w ∗ builtin_vector_class e c bits).
  Proof.
    iIntros (Htarget) "(%Hkind & (Hedge & Hheader & Hfact & Hrest) & Htype & Hshare & Hfields)
      (%Hbit & Hflags & Hoff)".
    iDestruct "Hrest" as (a c') "(%Hdata & Hmod & Hweak & [%Hword Hword] & Hcls & Hself)".
    have Hc := proj1 (class_required _ _ _ (proj1 Hdata)).
    have Hkind' := proj1 Hkind. rewrite /flags in Hkind'.
    have Heq : c' = c by congruence. subst c'.
    rewrite /vector_fields /builtin_vector_info /= Hbit /vector_word /vector_field
      offset_loc_sz1; last done.
    iEval (rewrite Htarget) in "Hword".
    iSplitL "Htype Hflags Hoff Hword"; first by iFrame.
    iIntros "(Htype & Hflags & _ & Hoff & Hword)".
    iSplitR "Hflags Hoff"; last by iFrame.
    iFrame "Htype Hshare Hfields". iSplit; first done.
    iFrame "Hedge Hheader Hfact". iExists a, c.
    rewrite /temporary Htarget. by iFrame.
  Qed.
End Function.
