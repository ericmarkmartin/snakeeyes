From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Construction SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Binary.
From SnakeEyes.CPython Require Import SizeDispatch TruthDispatch ListRows ListRuntime
  ReservePool ListRetain ListDeleteRelease SequenceFast ListFast ListTake ListRepeatSlot
  ListRepeatReserve ListResizeFrame ListConcatCode ListExtend ListExtendCode ListExtendFrame
  ListExtendLocked ListExtendStorage ListExtendLoan ListExtendRows ListExtendAccess
  ListExtendTemporary.

Local Open Scope Z_scope.

Record extension_path := ExtensionPath {
  el_acquire : fast_env; el_loop : extension_symbols;
  el_append : append_symbols; el_resize : resize_symbols;
  el_message : loc; el_fast : loc; el_drop : loc; el_copy : loc; el_malloc : loc
}.

Section Path.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Implicit Types (w : sequence_world Id) (x y : Id) (header : sequence_header Id)
    (xs ys : list Id) (roots : gmultiset Id).

  Variable effects : sequence_effects Id loc.

  Local Notation extra := (extension_extra ptr).
  Local Notation guard := (extension_guard γ outside resident).
  Local Notation result := (extended token γ η ptr outside resident reserve effects).

  Definition locked_entries path ext l is_list :=
    let f := el_acquire path in let r := el_resize path in
    (⌜ex_list ext = sf_list f ∧ ex_tuple ext = sf_tuple f ∧ resize_error r = rl_oom l⌝ ∗
     fntbl_entry (ex_fast ext) (impl_list_extend_lock_held (el_message path)
       (el_fast path) (el_drop path) (el_copy path)) ∗
     fast_entries f (el_fast path) ∗ fast_retain f ∗ guarded_decrement (el_drop path) ∗
     extension_config token (el_loop path) (el_copy path) is_list (el_append path)
       r (el_malloc path) ∗ repeat_exhausted effects reserve l)%I.

  Definition extend_entries path ext l api is_list :=
    (fntbl_entry api (extend_body ext l) ∗
      fntbl_entry (ex_type ext) (impl_Py_IS_TYPE (sf_type (el_acquire path))) ∗
      locked_entries path ext l is_list)%I.

  Lemma wp_locked_rows path ext l is_list w x y hx hy xs ys :
    x ≠ y -> payloads w !! x = Some (hx, Published ListPayload xs) ->
    payloads w !! y = Some (hy, Published (extension_family is_list) ys) ->
    ptr (sequence_class hx) = ex_list ext ->
    ptr (sequence_class hy) = (if is_list then ex_list ext else ex_tuple ext) ->
    locked_entries path ext l is_list -∗
    guard y -∗ extra is_list y hy ys -∗ runtime w None -∗
    WP call_pair (ex_fast ext) (ptr x) (ptr y)
      {{ extend_status (result is_list y hy w x hx xs ys) }}.
  Proof.
    iIntros (Hne Hx Hy Hlist Hty)
      "(%Hlink & Hlocked & Hfast & Hnew & Hdec & Hcopy & Hoom) Hguard Hextra Hw".
    destruct Hlink as (Hl & Ht & Herr). rewrite Hl in Hlist. rewrite Hl Ht in Hty.
    iApply (wp_list_extend_locked with "Hlocked").
    iPoseProof (wp_extension_acquire token γ η ptr outside resident reserve
      (el_acquire path) (el_fast path) (el_message path) is_list w x y hx hy xs ys
      Hne Hx Hy Hlist Hty with "Hfast Hnew Hw Hextra") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "(-> & #Hlive & Hroot & Hw & Hextra)".
    iDestruct (loc_in_bounds_ptr_in_range with "Hlive") as %[Hlo _].
    have Hnonnull : ptr y ≠ NULL_loc by intros Heq; rewrite Heq in Hlo.
    iExists (ptr y). iSplit; first done. iSplitR; first by iApply wp_if_precond_alloc.
    rewrite decide_False; last done.
    iPoseProof (borrow_extension token γ η ptr is_list w x y hy ys Hne Hy with "Hextra") as "Hloan".
    iPoseProof (wp_extension_rows token γ η ptr outside resident reserve effects
      (el_loop path) (el_copy path) (el_append path) (el_resize path) (el_malloc path)
      l is_list (ptr y) (ptr (sequence_class hy)) w x hx xs ys _ Herr Hx
      with "Hcopy Hoom Hloan Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (r) "[Hextra Hout]".
    by iApply (extension_release with "Hdec Hroot Hguard Hextra Hout").
  Qed.

  (* The identity test distinguishes the self-repeat path. For two
     distinct live objects their disjoint upper count words establish
     distinct concrete addresses. *)
  Theorem wp_extend_exact_rows path ext l api is_list w x y hx hy xs ys :
    x ≠ y -> payloads w !! x = Some (hx, Published ListPayload xs) ->
    payloads w !! y = Some (hy, Published (extension_family is_list) ys) ->
    ptr (sequence_class hx) = ex_list ext ->
    ptr (sequence_class hy) = (if is_list then ex_list ext else ex_tuple ext) ->
    extend_entries path ext l api is_list -∗
    guard y -∗ extra is_list y hy ys -∗ runtime w None -∗
    WP call_pair api (ptr x) (ptr y) {{ result is_list y hy w x hx xs ys }}.
  Proof.
    iIntros (Hne Hx Hy Hlist Hty) "(Hapi & Hcheck & Hpath) Hguard Hextra Hw".
    iAssert (fntbl_entry (sf_type (el_acquire path)) impl_Py_TYPE) as "#Hget".
    { by iDestruct "Hpath" as "(_ & _ & (_ & $ & _) & _)". }
    iDestruct (open_extension token γ η ptr outside resident reserve is_list w x y hx hy xs ys
      Hne Hx Hy with "Hw Hextra") as (R Haddr) "(#Hp & #Hq & #Hlist & #Hty & Hclass & HR & Hclose)".
    iEval (rewrite Hlist) in "Hlist".
    iApply (wp_extend_exact ext l api (sf_type (el_acquire path)) (ptr x) (ptr y)
      (ptr (sequence_class hy)) R _ Haddr with "Hapi Hget Hcheck Hp Hq Hty Hlist Hclass HR").
    { destruct is_list; [by left|by right]. }
    iIntros "Hclass HR". iDestruct ("Hclose" with "Hclass HR") as "[Hw Hextra]".
    by iApply (wp_locked_rows _ _ _ _ _ _ _ _ _ _ _ Hne Hx Hy Hlist Hty
      with "Hpath Hguard Hextra Hw").
  Qed.
End Path.
