From iris.base_logic.lib Require Import ghost_map invariants.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects ObjectTable MethodDef CFunctions FunctionStorage.
From SnakeEyes.Iris Require Import Ownership CFunctions.
From SnakeEyes.CAPI Require Import Binary Reference MethodDef CFunctions.
From SnakeEyes.CPython Require Import ReferenceCode Retain ReferenceCounts CFunctionFrame
  CFunctionView CFunctionCheck CFunctionClients CFunctionHeap CFunctionInstall CFunctionOpen
  Thread VectorFields VectorDispatch VectorExport VectorSingle VectorBuiltin VectorOneFrame BuiltinVectorFrame
  BuiltinVector BuiltinVectorLink BuiltinVectorHeap.
From SnakeEyes.Examples.VectorCall Require Code.
From SnakeEyes.Examples.CFunctions Require Import Code Proof.

Section Echo.
  Context {Fn E : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_mapG Σ Id (builtin Id Fn)}.
  Local Notation W := (function_world Id Fn).
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable rest inner : option E -> iProp Σ.
  Variable ordinary method : Id.
  Variable header : loc -> iProp Σ.
  Variable N : namespace.
  Variable address : Fn -> loc.
  Variable retain : loc.
  Variable check : effect W unit E.
  Variable entered : iProp Σ.
  Variable vector : vector_symbols.
  Variable builtin_env : builtin_vector_symbols.
  Variable t : loc.

  Local Notation class_of := (@builtin_class Id Fn ordinary method).
  Local Notation runtime := (function_runtime γ η ptr outside rest class_of).
  Local Notation nested := (function_runtime γ η ptr outside inner class_of).
  Local Notation receiver := (counted_receiver γ ptr).
  Local Notation edge := (counted_owned γ ptr).
  Local Notation ref := (reference receiver).
  Local Notation registered := (echo_code address retain).
  Local Notation owned := (function_ownership γ η ptr class_of header N address registered).
  Local Notation ready := (callable_function γ η ptr class_of header N address registered).
  Local Notation remaining := (function_remainder γ η ptr class_of header).
  Local Notation resolve := (λ _ : W, ptr).
  Local Notation resident := (λ w : W, live (table_heap w)).
  Local Notation view := (inspected N address registered resident resolve).

  Definition echo_dispatch slot : iProp Σ :=
    (vd_entries runtime edge vector t ∗
      fntbl_entry (fn_loc slot) (bv_body builtin_env true) ∗
      bv_entries check runtime nested entered builtin_env t ∗
      ∃ xinc inc, fntbl_entry retain (ReferenceCode.impl_Py_IncRef xinc) ∗
        fntbl_entry xinc (ReferenceCode.impl_Py_XINCREF inc) ∗
        fntbl_entry inc ReferenceCode.impl_Py_INCREF)%I.

  Definition echo_vector_entries api slot : iProp Σ :=
    (fntbl_entry api (onearg_body vector) ∗ thread_get runtime (vc_get vector) t ∗
      echo_dispatch slot)%I.

  Definition echo_client_entries client api slot : iProp Σ :=
    (fntbl_entry client (SnakeEyes.Examples.VectorCall.Code.impl_client_one api) ∗
      fntbl_entry api (vector_body vector) ∗ thread_get runtime (vc_get vector) t ∗
      echo_dispatch slot)%I.

  Definition echo_source offset api slot : iProp Σ :=
    (single_source runtime vector t api offset ∗ echo_dispatch slot)%I.

  Lemma native_echo_source api slot :
    echo_vector_entries api slot -∗ echo_source true api slot.
  Proof.
    iIntros "(Hapi & Hget & $)". by iApply (native_single_source with "Hapi Hget").
  Qed.

  Lemma client_echo_source client api slot :
    echo_client_entries client api slot -∗ echo_source false client slot.
  Proof.
    iIntros "(Hclient & Hapi & Hget & $)".
    by iApply (client_single_source with "Hclient Hapi Hget").
  Qed.

  Definition echo_outcome y w v : iProp Σ :=
    ((⌜v = val_of_loc (ptr y) ∧ check w (Returned tt) w⌝ ∗ root γ y ∗ runtime w None) ∨
       (⌜val_to_loc v = Some NULL_loc⌝ ∗ ∃ err after,
          ⌜check w (Raised err) after⌝ ∗ runtime after (Some err)))%I.

  Definition echo_vector_result e getters bits h x b p y w v : iProp Σ :=
    (builtin_vector_class e OneArg bits ∗ remaining e h x b ∗ view getters h w (Some b) ∗
      ref p y ∗ echo_outcome y w v)%I.

  (* The constructor selects the vectorcall slot from the method flags.
     The slot loads the echo function from the registered PyMethodDef.
     In particular no callback specification is assumed. *)
  Theorem wp_callable_echo offset e api slot fn bits h x b p y w :
    one_argument e = fn_loc slot ->
    address (callback_code b) = fn_loc fn ->
    (forall mid, check w (Returned tt) mid -> mid = w) ->
    echo_source offset api slot -∗ builtin_vector_class e OneArg bits -∗
    ready e OneArg h x b w -∗ ref p y -∗ runtime w None -∗
    WP call_pair api h p {{ v, builtin_vector_class e OneArg bits ∗
      ready e OneArg h x b w ∗ ref p y ∗ echo_outcome y w v }}.
  Proof.
    iIntros (Hslot Hfn Hsame)
      "(Hsource & Hdispatch & Hslot & Hentries & Hrefs) Hclass Hready Hy Hw".
    iDestruct "Hrefs" as (xinc inc) "(Hretain & Hxinc & Hinc)".
    iDestruct (callable_vector_fields γ η ptr class_of header N address registered
      e OneArg h x b w (Some slot) bits Hslot with "Hready Hclass") as "[Hfields Hclose]".
    set R := (builtin_vector_class e OneArg bits ∗ ready e OneArg h x b w ∗ ref p y)%I.
    iApply (wp_wand _ _ _ (λ v, (R ∗ object_post runtime edge
      (Effects.chain check (λ _, succeed y) w) v)%I) with "[-]"); first last.
    { iIntros (v) "[HR Hpost]". iDestruct "HR" as "(Hclass & Hready & Hy)".
      iFrame "Hclass Hready Hy". iDestruct "Hpost" as (out after Hrun) "Hnew".
      destruct Hrun as [[[]|err] [mid [Hcheck Hstep]]]; destruct Hstep as [-> ->].
      - iLeft. have Hmid := Hsame mid Hcheck. subst mid.
        iDestruct "Hnew" as "[Href Hw]".
        iDestruct "Href" as (r [Hv Hnz]) "[-> Hroot]". iFrame. iPureIntro.
        split; last done.
        destruct (val_of_to_loc _ _ Hv) as [Heq|[_ Heq]]; first done.
        by rewrite Heq in Hnz.
      - iRight. iDestruct "Hnew" as "[$ Hw]". iExists err, mid. by iFrame. }
    iApply (wp_known_single runtime edge vector t offset api h p slot _ w
      (Effects.chain check (λ _, succeed y)) R with "Hsource Hdispatch Hfields Hw").
    iIntros (args v Hv) "Hfields Hargs Hw".
    iDestruct ("Hclose" with "Hfields") as
      "[(%Hkind & Hkeep & Htype & Hshare & Hfields) Hclass]".
    iAssert (registered (definition b)) as "#Hecho".
    { iDestruct "Hfields" as (ml) "(_ & [_ #Hecho] & _)". done. }
    iPoseProof (wp_Py_IncRef nested receiver edge with "Hretain Hxinc Hinc []")
      as "Hinc"; first iApply function_arguments.
    iPoseProof (wp_echo nested receiver edge resident resolve with "Hecho Hinc") as "Hcb".
    iPoseProof (wp_cfunction_vectorcall_O check runtime nested receiver edge entered N address
      registered resident resolve builtin_env t offset (fn_loc slot) h b args v p y fn w
      (λ _ item, succeed item) Hfn Hv Hsame with "Hslot Hentries Hcb Hfields Hargs Hy Hw") as "H".
    iApply (wp_wand with "H"). iIntros (r) "(Hargs & Hfields & Hy & Hpost)".
    by iFrame.
  Qed.

  Theorem wp_owned_single_echo offset e getters api slot fn bits h x b p y w :
    rows w !! x = Some b -> convention_of (flags b) = Some OneArg ->
    ordinary_type e = getter_base getters -> one_argument e = fn_loc slot ->
    address (callback_code b) = fn_loc fn ->
    (forall mid, check w (Returned tt) mid -> mid = w) ->
    echo_source offset api slot -∗ builtin_vector_class e OneArg bits -∗
    owned e h x -∗ ref p y -∗ runtime w None -∗
    WP call_pair api h p {{ echo_vector_result e getters bits h x b p y w }}.
  Proof.
    iIntros (Hrow Hkind Hbase Hslot Hfn Hsame) "Hsource Hclass Howned Hy Hw".
    have Hordinary : convention_of (flags b) ≠ Some DefiningClass by congruence.
    iDestruct (open_callable_function γ η ptr outside rest class_of header N address registered
      e w h x b Hrow Hordinary with "Howned Hw") as "[(%c & Hready) Hw]".
    iAssert (⌜c = OneArg⌝)%I as %->.
    { iDestruct "Hready" as "[%Hdata _]". iPureIntro. destruct Hdata. congruence. }
    iPoseProof (wp_callable_echo offset e api slot fn bits h x b p y w Hslot Hfn Hsame
      with "Hsource Hclass Hready Hy Hw") as "H".
    iApply (wp_wand with "H"). iIntros (r) "(Hclass & Hready & Hy & Hout)".
    iDestruct (callable_getter_view γ η ptr class_of header N address registered
      e getters OneArg h x b w Hbase with "Hready") as "[Hkeep Hview]". by iFrame.
  Qed.

  Theorem wp_owned_vector_echo e getters api slot fn bits h x b p y w :
    rows w !! x = Some b -> convention_of (flags b) = Some OneArg ->
    ordinary_type e = getter_base getters -> one_argument e = fn_loc slot ->
    address (callback_code b) = fn_loc fn ->
    (forall mid, check w (Returned tt) mid -> mid = w) ->
    echo_vector_entries api slot -∗ builtin_vector_class e OneArg bits -∗
    owned e h x -∗ ref p y -∗ runtime w None -∗
    WP call_pair api h p {{ echo_vector_result e getters bits h x b p y w }}.
  Proof.
    iIntros (Hrow Hkind Hbase Hslot Hfn Hsame) "Hsupport".
    iPoseProof (native_echo_source with "Hsupport") as "H".
    by iApply (wp_owned_single_echo true e getters api slot fn bits h x b p y w
      Hrow Hkind Hbase Hslot Hfn Hsame with "H").
  Qed.

  Theorem wp_owned_client_echo e getters client api slot fn bits h x b p y w :
    rows w !! x = Some b -> convention_of (flags b) = Some OneArg ->
    ordinary_type e = getter_base getters -> one_argument e = fn_loc slot ->
    address (callback_code b) = fn_loc fn ->
    (forall mid, check w (Returned tt) mid -> mid = w) ->
    echo_client_entries client api slot -∗ builtin_vector_class e OneArg bits -∗
    owned e h x -∗ ref p y -∗ runtime w None -∗
    WP call_pair client h p {{ echo_vector_result e getters bits h x b p y w }}.
  Proof.
    iIntros (Hrow Hkind Hbase Hslot Hfn Hsame) "Hsupport".
    iPoseProof (client_echo_source with "Hsupport") as "H".
    by iApply (wp_owned_single_echo false e getters client slot fn bits h x b p y w
      Hrow Hkind Hbase Hslot Hfn Hsame with "H").
  Qed.
End Echo.
