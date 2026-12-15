From iris.base_logic.lib Require Import invariants.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result MethodDef CFunctions.
From SnakeEyes.Iris Require Import Contract CFunctions.
From SnakeEyes.CAPI Require Import Binding MethodDef Reference CFunctions.
From SnakeEyes.CPython Require Import ReferenceCode Retain BufferFillOwner
  CFunctionFrame CFunctionSwitch CFunctionClass CFunctionStorage CFunctionWrite
  CFunctionAlloc CFunctionError.

Local Open Scope string_scope.

Lemma ordinary_case c p :
  c ≠ DefiningClass ->
  class_branch c p = (if bool_decide (p ≠ NULL_loc) then "#14" else "#11").
Proof. by destruct c. Qed.

Section New.
  Context `{!refinedcG Σ} {W O Fn E : Type}.
  Variable m : function_model W O Fn E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver edge : loc -> O -> iProp Σ.
  Variable untracked tracked : W -> convention -> loc -> iProp Σ.
  Variable N : namespace.
  Variable address : Fn -> loc.
  Variable code : method_def Fn -> iProp Σ.

  Definition constructor_dependencies e : iProp Σ :=
    (new_storage m runtime untracked e ∗ track_storage runtime untracked tracked e ∗
     flags_error m runtime e ∗ class_error m runtime e ∗
     argument_counts runtime receiver edge ∗
     ∃ xinc inc, fntbl_entry (method_xnewref e) (impl__Py_XNewRef xinc) ∗
       fntbl_entry (method_newref e) (impl__Py_NewRef inc) ∗
       fntbl_entry xinc (impl_Py_XINCREF inc) ∗ fntbl_entry inc impl_Py_INCREF)%I.

  (* The same live count that justifies cloning also gives the bounds
     needed to compare the class pointer against NULL. *)
  Lemma class_test p cls w :
    argument_counts runtime receiver edge -∗ live_argument receiver p cls -∗ runtime w None -∗
    wp_if_precond p ∗ ⌜p = NULL_loc ↔ cls = None⌝ ∗
    live_argument receiver p cls ∗ runtime w None.
  Proof.
    iIntros "#Hcounts Harg Hw". destruct cls as [x|].
    - iDestruct "Harg" as "[%Hnz Harg]".
      iAssert (loc_in_bounds p 0) with "[Harg Hw]" as "#Hb".
      { iDestruct ("Hcounts" $! p x w None with "[] Harg Hw") as (n _) "[[Hb _] _]"; first done.
        iApply (loc_in_bounds_shorten with "Hb"). lia. }
      iSplitR; first by iApply wp_if_precond_alloc. iFrame. iSplit; last done.
      iPureIntro. split; [by intros ->|discriminate].
    - iDestruct "Harg" as %->. iFrame. iSplitR; first iApply wp_if_precond_null. done.
  Qed.

  Lemma wps_method_case e frame a b c w :
    method_layout frame -> convention_of (flags b) = Some c ->
    constructor_dependencies e -∗
    method_stack frame a None (Some NULL_loc) (Some (vector_entry e c)) -∗
    method_inputs receiver a b -∗ runtime w None -∗
    WPs Goto (method_kind c) {{ method_blocks e frame,
      method_return m runtime receiver edge tracked e frame a b w }}.
  Proof.
    iIntros (Hl Hconv) "(#Hnew & #Htrack & _ & #Herr & #Hcounts & Hrefs)
      Hstack (Hself & Hmodule & Hcls) Hw".
    iDestruct "Hrefs" as (xinc inc) "(#Hx & #Hn & #Hxinc & #Hinc)".
    iDestruct (method_clones with "Hx Hn Hxinc Hinc Hcounts") as "[#Hclass #Hclone]".
    iDestruct (class_test with "Hcounts Hcls Hw") as "(Htest & %Hnull & Hcls & Hw)".
    iAssert (method_inputs receiver a b) with "[$Hself $Hmodule $Hcls]" as "Hinputs".
    iApply (wps_method_class _ _ _ _ _ Hl with "Htest Hstack"). iIntros "Hstack".
    rewrite /flags in Hconv.
    have Hcase : c = DefiningClass ∨ c ≠ DefiningClass by destruct c; auto; right; discriminate.
    destruct Hcase as [->|Hordinary].
    - rewrite /class_branch. destruct (defining_class b) as [x|] eqn:Hcls.
      + have Hcheck : method_check b = Accepted DefiningClass by
          rewrite /method_check /check_method Hconv Hcls.
        rewrite bool_decide_false; last by intros Heq; apply Hnull in Heq.
        by iApply (wps_allocate_method _ _ _ _ _ _ _ _ _ _ _ _ Hl Hcheck Hcls
          with "Hnew Htrack Hclass Hclone Hstack Hinputs Hw").
      + have Hcheck : method_check b = Rejected MissingClass by
          rewrite /method_check /check_method Hconv Hcls.
        rewrite bool_decide_true; last by apply Hnull.
        by iApply (wps_class_error _ _ _ _ _ _ _ _ _ _ _ true Hl Hcheck
          with "Herr Hstack Hinputs Hw").
    - rewrite (ordinary_case _ _ Hordinary). destruct (defining_class b) as [x|] eqn:Hcls.
      + have Hcheck : method_check b = Rejected UnexpectedClass by
          rewrite /method_check /check_method Hconv Hcls; destruct c.
        rewrite bool_decide_true; last by intros Heq; apply Hnull in Heq.
        by iApply (wps_class_error _ _ _ _ _ _ _ _ _ _ _ false Hl Hcheck
          with "Herr Hstack Hinputs Hw").
      + have Hcheck : method_check b = Accepted c by
          rewrite /method_check /check_method Hconv Hcls; destruct c.
        rewrite bool_decide_false; last by intros Hnz; apply Hnz, Hnull.
        by iApply (wps_allocate_function _ _ _ _ _ _ _ _ _ _ _ _ Hl Hcheck Hordinary Hcls
          with "Hnew Htrack Hclone Hstack Hinputs Hw").
  Qed.

  Theorem wp_method_physical e api a b w :
    fntbl_entry api (method_body e) -∗ constructor_dependencies e -∗
    method_entry N address code (arg_def a) (definition b) -∗
    method_inputs receiver a b -∗ runtime w None -∗
    WP creation_call WithClass api (arg_def a,arg_self a,arg_module a,arg_class a)
      {{ constructor_result m runtime receiver edge tracked e a b w }}.
  Proof.
    iIntros "#Hapi #Hdeps #Hentry Hinputs Hw".
    iApply (wp_method_frame _ _ _ e api a (definition b) _ with "Hapi Hentry").
    iIntros (frame Hl) "Hstack Hname Hflags".
    iApply (wps_method_switch _ _ _ _ _ Hl with "Hstack Hflags"). iIntros "Hstack Hflags".
    rewrite /switch_label. destruct (convention_of (method_flags (definition b))) as [c|] eqn:Hconv.
    - iApply (wps_install_vector e frame a c _ with "Hstack"). iIntros "Hstack".
      iApply (wps_method_kind _ _ _ _ _ _ Hl Hconv with "Hstack Hflags"). iIntros "Hstack".
      by iApply (wps_method_case _ _ _ _ _ _ Hl Hconv with "Hdeps Hstack Hinputs Hw").
    - iDestruct "Hdeps" as "(_ & _ & #Herr & _)".
      have Hbad : method_check b = Rejected BadCallFlags by rewrite /method_check /check_method Hconv.
      by iApply (wps_flags_error _ _ _ _ _ _ _ _ _ _ Hl Hbad with "Herr Hname Hstack Hinputs Hw").
  Qed.

  Variable owned : loc -> O -> iProp Σ.

  (* Publication is a logical resource update. It takes the tracked
     object with its final header, field values and retained edges. *)
  Definition publish_builtin e : iProp Σ :=
    (□ ∀ a b c p w, ⌜method_check b = Accepted c⌝ -∗
      ⌜match defining_class b with Some x => class_object m w x | None => True end⌝ -∗
      method_entry N address code (arg_def a) (definition b) -∗
      tracked w c p -∗ initialized_method e c p a -∗ method_inputs edge a b -∗ runtime w None ==∗
      ∃ x after, ⌜allocate m b c w (Returned x) after ∧ inspect m after x = Some b⌝ ∗
        owned p x ∗ runtime after None)%I.

  Theorem wp_PyCMethod_New e api :
    fntbl_entry api (method_body e) -∗ constructor_dependencies e -∗ publish_builtin e -∗
    create_api m runtime receiver owned N address code WithClass api.
  Proof.
    iIntros "#Hapi #Hdeps #Hpublish !>" (dp p q r d self module cls w [_ Hcls])
      "#Hentry Hp Hq Hr Hw".
    set a := MethodArgs dp p q r. set b := Builtin d self module cls.
    iPoseProof (wp_method_physical e api a b w with "Hapi Hdeps Hentry [$Hp $Hq $Hr] Hw") as "Hcall".
    iApply wp_fupd. iApply (wp_wand with "Hcall"). iIntros (v) "[Hinputs [[-> Herr]|Hsuccess]]".
    - iDestruct "Herr" as (err after Herror) "Hw". iModIntro.
      iExists (Raised err). iSplitR; first by iPureIntro; apply val_to_of_loc.
      iExists after. iFrame. done.
    - iDestruct "Hsuccess" as (h c [-> Hcheck]) "(Hobject & Hgc & Hedges & Hw)".
      iAssert (⌜h.2 ≠ 0⌝)%I with "[Hobject]" as %Hnz; first by iDestruct "Hobject" as "[$ _]".
      iMod ("Hpublish" $! a b c h w with "[] [] Hentry Hgc Hobject Hedges Hw")
        as (f after Hcreated) "[Howned Hw]"; [done|done|].
      iModIntro. iExists (Returned f). iSplitL "Howned".
      + iExists h. iFrame. iPureIntro. split; [apply val_to_of_loc|done].
      + iExists after. iFrame. iPureIntro. by rewrite /create -/(method_check b) Hcheck.
  Qed.
End New.
