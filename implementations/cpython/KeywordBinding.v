From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Calls VectorCall.
From SnakeEyes.CAPI Require Import Ternary Reference Calls VectorCall.
From SnakeEyes.CPython Require Import Thread CheckCall VectorFields VectorBridge VectorDictFrame
  MakeTpCallFrame BoundCallCode BoundVector BoundCall BoundPublic
  PackedCallFrame PackedCall PackedCallLoan DictCountCode KeywordArguments.

Section Entry.
  Context `{!refinedcG Σ} {W E : Type}.
  Variable runtime : W -> option E -> iProp Σ.

  (* Both public entries can use this rule when dispatch really did
     resolve a vector target. No tp_call fallback is licensed here. *)
  Definition kw_entry (api vector t : loc) :=
    (□ ∀ p a k w (Φ : val -> iProp Σ), runtime w None -∗
      (runtime w None -∗ ∃ fn info, vector_fields p (Some fn) info ∗
        (vector_fields p (Some fn) info -∗
          WP bc_vector_call vector t (fn_loc fn) p a k {{ Φ }})) -∗
      WP call_three api p (val_of_loc a) k {{ Φ }})%I.

  Lemma kw_vector_entry env e api t :
    pk_entries env e api -∗ thread_get runtime (vc_get env) t -∗
    kw_entry api (pk_invoke e) t.
  Proof.
    iIntros "#Hentry #Hget !>" (p a k w Φ) "Hw Hrun".
    by iApply (wp_pk_selected with "Hentry Hget Hw Hrun").
  Qed.

  Lemma kw_object_entry env mt dict api internal vector get t :
    fntbl_entry api (impl_PyObject_Call internal get) -∗
    bc_entries mt dict vector env internal -∗ thread_get runtime get t -∗
    kw_entry api vector t.
  Proof.
    iIntros "#Hentry #Hcode #Hget !>" (p a k w Φ) "Hw Hrun".
    iApply (wp_PyObject_Call with "Hentry Hget Hw").
    iIntros "Hw". iApply (wp__PyObject_Call with "Hcode").
    iDestruct ("Hrun" with "Hw") as (fn info) "[Hfields Hrun]".
    iExists (Some fn), info. by iFrame.
  Qed.
End Entry.

Section Implementation.
  Context {W Key S E : Type} `{Countable Id, !refinedcG Σ}.
  Variable m : vector_model W Id Key S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable address : Id -> loc.
  Variable resolve : W -> Id -> option addr.

  Definition kw_services mt dict vector size t :=
    (bc_vector_entries mt dict vector size ∗
      fntbl_entry (vk_size dict) impl_PyDict_GET_SIZE ∗
      check_spec runtime owned t (mt_check mt) ∗
      vector_callbacks m runtime receiver owned address resolve ∗
      kw_provider m runtime receiver owned address resolve dict t)%I.

  (* Re-establish the public Iris contract for an absent, empty or
     nonempty keyword dictionary. Only the last case needs temporary
     arguments and the extra result check. *)
  Theorem implement_packed_api mt dict api vector size t :
    kw_entry runtime api vector t -∗
    vector_target_access m runtime receiver resolve -∗
    kw_services mt dict vector size t -∗
    packed_api m runtime receiver owned api.
  Proof.
    iIntros "#Hentry #Htarget (#Hbody & #Hdict & #Hcheck & #Hcallbacks & #Hsource) !>"
      (p a k f args keywords w Hroute Htuple Hvalid) "Hp Ha Hk Hw".
    iAssert (WP call_three api p (val_of_loc a) k
      {{ packed_response m runtime receiver owned p a k f args keywords w }})%I
      with "[Hp Ha Hk Hw]" as "Hcall".
    { iApply ("Hentry" with "Hw").
      iIntros "Hw". iDestruct ("Htarget" with "Hp Hw") as "[%Hresolve Hfields]".
      destruct (proj2 Hresolve Hroute) as [fn Hfn].
      iEval (rewrite Hfn) in "Hfields".
      iDestruct "Hfields" as (info) "[Hfields Hclose]".
      iExists fn, info. iFrame "Hfields". iIntros "Hfields".
      iDestruct ("Hclose" with "Hfields") as "[Hp Hw]".
      iPoseProof ("Hsource" $! fn p a k f args keywords w with "[//] [//] [//]") as "Hinputs".
      by iApply (wp_vector_packed m runtime receiver owned address resolve dict t mt vector
        size fn p a k f args keywords w Hroute Hfn with
        "Hbody Hdict Hcheck Hcallbacks Hinputs Hp Ha Hk Hw"). }
    iApply (wp_wand with "Hcall"). iIntros (v) "(Hp & Ha & Hk & Hpost)".
    iEval (rewrite callback_result_equiv) in "Hpost".
    iDestruct "Hpost" as (out) "[Href Hout]". iExists out. by iFrame.
  Qed.
End Implementation.
