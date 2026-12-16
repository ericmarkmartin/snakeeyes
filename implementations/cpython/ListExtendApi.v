From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Construction SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Binary Stack Branch IntBranch.
From SnakeEyes.CPython Require Import Fields Probe SizeDispatch SequenceCheck IndexedFrame
  ReservePool ListRows ListRuntime ListTake ListRepeatSlot ListConcatCode ListExtend
  ListExtendAccess ListExtendTemporary ListExtendPath ListExtendPublic.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition public_extend env extend :=
  impl_PyList_Extend (append_filename env) (append_feature env)
    (append_type env) (append_bad env) extend.

Section Public.
  Context `{!refinedcG Σ}.

  Definition public_extend_entries env extend api :=
    (fntbl_entry api (public_extend env extend) ∗
     fntbl_entry (append_type env) impl_Py_TYPE ∗
     fntbl_entry (append_feature env) impl_PyType_HasFeature)%I.


  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Variable effects : sequence_effects Id loc.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).

  (* PyList_Extend is a CPython-specific entry point in this release.
     It returns the integer status directly, without a new receiver root. *)
  Theorem wp_PyList_Extend_exact path ext l extend api is_list w x y hx hy xs ys :
    x ≠ y -> payloads w !! x = Some (hx, Published ListPayload xs) ->
    payloads w !! y = Some (hy, Published (extension_family is_list) ys) ->
    ptr (sequence_class hx) = ex_list ext ->
    ptr (sequence_class hy) = (if is_list then ex_list ext else ex_tuple ext) ->
    public_extend_entries (el_append path) extend api -∗
    extend_entries token reserve effects path ext l extend is_list -∗
    extension_guard γ outside resident y -∗ extension_extra ptr is_list y hy ys -∗
    runtime w None -∗
    WP call_pair api (ptr x) (ptr y)
      {{ extended token γ η ptr outside resident reserve effects is_list y hy w x hx xs ys }}.
  Proof.
    iIntros (Hne Hx Hy Hlist Hty) "(Hapi & Hget & Hfeature) Hcode Hguard Hextra Hw".
    iDestruct "Hw" as (roots pool Hr) "(Hseq & Hcounts & Hupper & Hrows & Hpool)".
    iEval (rewrite /list_rows (big_sepM_delete _ _ _ _ Hx)) in "Hrows".
    iDestruct "Hrows" as "[[Hpub Hentry] Hrest]".
    iDestruct "Hentry" as (base cap flags Hflag) "(Htype & Hflags & Hheader & Hslots)".
    iApply (wp_PyList_Extend _ _ _ _ _ _ _ _ _ _ _ Hflag with
      "Hapi Hget Hfeature Htype Hflags").
    iIntros "Htype Hflags".
    iPoseProof (close_list_row _ _ _ _ _ _ _ _ Hx with
      "Hpub [Htype Hflags Hheader Hslots] Hrest") as "Hrows".
    { iExists base, cap, flags. by iFrame. }
    iApply (wp_extend_exact_rows token γ η ptr outside resident reserve effects
      path ext l extend is_list w x y hx hy xs ys Hne Hx Hy Hlist Hty
      with "Hcode Hguard Hextra").
    iExists roots, pool. by iFrame.
  Qed.
End Public.
