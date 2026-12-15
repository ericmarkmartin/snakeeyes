From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Attributes ContextManager.
From SnakeEyes.Iris Require Import Ownership Attributes Contract Reference.

Section Roots.
  Context `{Countable Id, !objectsG Σ Id} {W Slot E : Type}.
  Variable γ : object_names.
  Variable model : context_model W Id Slot E.
  Local Notation attrs := (methods model).

  (* While an exception is being handled, its root is held separately
     from the pending indicator. A false verdict restores it. A true
     verdict or a replacement releases it. This proof works even when
     the replacement is another reference to the same object. *)
  Lemma finish_indicator {A : Type} (exception_id : E -> Id) h original verdict :
    root γ (exception_id original) -∗ graph_state γ exception_id h (pending_error verdict) ==∗
    graph_state γ exception_id h (pending_error (@resolve_exception A E original verdict)).
  Proof.
    iIntros "Horiginal Hgraph". destruct verdict as [[]|replacement].
    - iApply (graph_release with "Hgraph Horiginal").
    - iModIntro. iApply indicator_transfer. by iFrame.
    - iApply (graph_release with "Hgraph Horiginal").
  Qed.

  (* Without a getter the class attribute is already the object to save.
     A descriptor getter instead owes a root for its actual return value. *)
  Lemma bind_direct_method roots which x w y :
    class_field (graph attrs w) (ancestors attrs w) x (method_name which) = Some y ->
    getter (descriptor attrs w y) = None ->
    object_store γ (graph attrs w) roots ==∗
    object_store γ (graph attrs w) (roots ⊎ {[+ y +]}) ∗ root γ y ∗
    ⌜bind_method model which x w (Returned y) w⌝.
  Proof.
    iIntros (Hfield Hgetter) "Hs".
    iMod (root_special_method _ _ _ _ _ _ _ Hfield with "Hs") as "[$ $]".
    iModIntro. iPureIntro. by rewrite /bind_method Hfield Hgetter.
  Qed.

  (* The manager's class can be edited by __enter__ or the body.
     Fresh lookup sees the replacement, while the saved target stays live. *)
  Lemma saved_exit_across_override (h : object_heap Id) ancestors roots x d c saved replacement :
    object_at h x d -> x <> class_id d ->
    class_field h ancestors x (method_name ExitMethod) = Some saved ->
    live h replacement ->
    let updated := put_attribute c (method_name ExitMethod) replacement in
    let changed := <[class_id d := Some updated]> h in
    object_store γ h roots -∗ object_fact γ (class_id d) 1 c ==∗
    object_store γ changed (roots ⊎ {[+ saved +]}) ∗ object_fact γ (class_id d) 1 updated ∗
    root γ saved ∗ ⌜live changed saved⌝ ∗
    ⌜class_field changed ancestors x (method_name ExitMethod) = Some replacement⌝.
  Proof.
    iIntros (Hx Hne Hfield Hlive updated changed) "Hs Hc".
    iMod (root_special_method _ _ _ _ _ _ _ Hfield with "Hs") as "[Hs Hsaved]".
    iMod (object_put_attribute _ _ _ _ _ (method_name ExitMethod) replacement Hlive
      with "Hs Hc") as "[Hs Hc]".
    iDestruct (root_live with "Hs Hsaved") as %Hsaved.
    iModIntro. iFrame. iPureIntro. split; first done.
    eapply (class_field_here _ _ _ d updated).
    - have Hcx : class_id d <> x by congruence.
      by rewrite /object_at /changed lookup_insert_ne.
    - by rewrite /object_at /changed lookup_insert_eq.
    - simpl. by rewrite lookup_insert_eq.
  Qed.
End Roots.

Section Manager.
  Context {Σ : gFunctors} {W Slot E : Type} `{Countable Id}.
  Variable model : context_model W Id Slot E.
  Variable runtime : W -> option E -> iProp Σ.
  (* One independently transferable reference, for example root γ. *)
  Variable hold : Id -> iProp Σ.
  Local Notation pair_result := (api_result (Id * Id) E).

  Definition pair_refs (out : pair_result) : iProp Σ :=
    match out with
    | Returned (a, b) => (hold a ∗ hold b)%I
    | Raised _ => emp%I
    end.

  Definition pair_spec (action : Id -> W -> pair_result -> W -> Prop)
      (entry : binding Σ Id pair_result) : iProp Σ :=
    (□ ∀ x w, hold x -∗ runtime w None -∗ run entry x (λ out, ∃ after,
       ⌜action x w out after⌝ ∗ pair_refs out ∗ runtime after (pending_error out)))%I.

  Variable prepare : binding Σ Id pair_result.
  Variable enter : binding Σ Id (api_result Id E).
  Variable discard : binding Σ Id unit.
  Variable lookup : binding Σ (manager_method * Id) (api_result Id E).

  Definition returned_ref (out : api_result Id E) : iProp Σ :=
    match out with Returned obj => hold obj | Raised _ => emp%I end.

  Definition method_spec : iProp Σ :=
    (□ ∀ which x w, hold x -∗ runtime w None -∗
      run lookup (which, x) (λ out, ∃ after,
        ⌜bind_method model which x w out after⌝ ∗ hold x ∗ returned_ref out ∗
        runtime after (pending_error out)))%I.

  Definition invoke_enter_spec : iProp Σ :=
    (□ ∀ f w, hold f -∗ runtime w None -∗ run enter f (λ out, ∃ after,
       ⌜invoke_enter model f w out after⌝ ∗
       returned_ref out ∗
       runtime after (pending_error out)))%I.

  Definition discard_spec : iProp Σ :=
    (□ ∀ f err w, hold f -∗ runtime w err -∗ run discard f (λ _, ∃ after,
       ⌜drop_temporary model f err w after⌝ ∗ runtime after err))%I.

  Definition capture_binding : binding Σ Id pair_result.
  Proof.
    refine {| run := λ x Φ, run lookup (EnterMethod, x) (λ enter_result,
      match enter_result with
      | Raised e => run discard x (λ _, Φ (Raised e))
      | Returned f => run lookup (ExitMethod, x) (λ exit_result,
          match exit_result with
          | Returned saved => run discard x (λ _, Φ (Returned (f, saved)))
          | Raised e => run discard f (λ _, run discard x (λ _, Φ (Raised e)))
          end)
      end) |}.
    iIntros (x Φ Ψ) "Hcall Hk". iApply (run_wand with "Hcall").
    iIntros (first) "Hfirst". destruct first as [f|e].
    - iApply (run_wand with "Hfirst"). iIntros (second) "Hsecond".
      destruct second; iApply (run_wand with "Hsecond"); iIntros (u) "Hu".
      + by iApply "Hk".
      + iApply (run_wand with "Hu"). iIntros (v) "Hv". by iApply "Hk".
    - iApply (run_wand with "Hfirst"). iIntros (u) "Hu". by iApply "Hk".
  Defined.

  Lemma implement_capture :
    method_spec -∗ discard_spec -∗ pair_spec (capture model) capture_binding.
  Proof.
    iIntros "#Hlookup #Hdrop !>" (x w) "Hx Hw".
    iPoseProof ("Hlookup" $! EnterMethod x w with "Hx Hw") as "Hcall".
    iApply (run_wand lookup with "Hcall"). iIntros (enter_result) "Hfirst".
    iDestruct "Hfirst" as (first Henter) "(Hx & Hf & Hw)". destruct enter_result as [f|e].
    - iPoseProof ("Hlookup" $! ExitMethod x first with "Hx Hw") as "Hcall".
      iApply (run_wand lookup with "Hcall"). iIntros (exit_result) "Hsecond".
      iDestruct "Hsecond" as (mid Hexit) "(Hx & Hsaved & Hw)". destruct exit_result as [saved|e].
      + iApply (run_wand discard with "(Hdrop Hx Hw)"). iIntros (u) "Hu".
        iDestruct "Hu" as (ready Hrelease) "Hw". iExists ready. iFrame.
        iPureIntro. eapply Captured; eassumption.
      + iApply (run_wand discard with "(Hdrop Hf Hw)"). iIntros (u) "Hu".
        iDestruct "Hu" as (cleanup Hrelease) "Hw".
        iApply (run_wand discard with "(Hdrop Hx Hw)"). iIntros (v) "Hv".
        iDestruct "Hv" as (after Hmanager) "Hw". iExists after. iFrame.
        iPureIntro. eapply ExitLookupFailed; eassumption.
    - iApply (run_wand discard with "(Hdrop Hx Hw)"). iIntros (u) "Hu".
      iDestruct "Hu" as (after Hrelease) "Hw". iExists after. iFrame.
      iPureIntro. eapply EnterLookupFailed; eassumption.
  Qed.

  (* A successful capture returns (enter, saved exit). The enter call
     consumes only its own reference. On failure the exit is discarded
     without being called. *)
  Definition enter_binding : binding Σ Id pair_result.
  Proof.
    refine {| run := λ x Φ, run prepare x (λ bound,
      match bound with
      | Raised e => Φ (Raised e)
      | Returned (f, saved) => run enter f (λ result,
          match result with
          | Returned value => Φ (Returned (saved, value))
          | Raised e => run discard saved (λ _, Φ (Raised e))
          end)
      end) |}.
    iIntros (x Φ Ψ) "Hcall Hk". iApply (run_wand with "Hcall").
    iIntros (bound) "Hb". destruct bound as [[f saved]|e]; last by iApply "Hk".
    iApply (run_wand with "Hb"). iIntros (result) "Hr".
    destruct result as [value|e]; first by iApply "Hk".
    iApply (run_wand with "Hr"). iIntros (u) "Hu". by iApply "Hk".
  Defined.

  Lemma implement_enter :
    pair_spec (capture model) prepare -∗ invoke_enter_spec -∗ discard_spec -∗
    pair_spec (enter_context model) enter_binding.
  Proof.
    iIntros "#Hprepare #Henter #Hdiscard !>" (x w) "Hx Hw".
    iApply (run_wand prepare with "(Hprepare Hx Hw)"). iIntros (bound) "Hb".
    iDestruct "Hb" as (ready Hbound) "[Hrefs Hw]".
    destruct bound as [[f saved]|e].
    - iDestruct "Hrefs" as "[Hf Hsaved]".
      iApply (run_wand enter with "(Henter Hf Hw)"). iIntros (out) "Hr".
      iDestruct "Hr" as (mid Hcall) "[Href Hw]". destruct out as [value|e].
      + iExists mid. iFrame. iPureIntro. eapply Entered; eassumption.
      + iApply (run_wand discard with "(Hdiscard Hsaved Hw)"). iIntros (u) "Hu".
        iDestruct "Hu" as (after Hdrop) "Hw". iExists after. iFrame.
        iPureIntro. eapply EnterFailed; eassumption.
    - iExists ready. iFrame. iPureIntro. by apply CaptureFailed.
  Qed.

  Context {A : Type}.
  Variable body : Id -> W -> api_result A E -> W -> Prop.
  (* Resources accompanying a normal control transfer, e.g. ownership
     of a pending return value. A failing exit can consume these. *)
  Variable carry : A -> iProp Σ.
  Local Notation reason := (api_result A E).
  Local Notation outcome := (api_result (completion A) E).

  Definition transfer (r : reason) : iProp Σ :=
    match r with Returned a => carry a | Raised _ => emp%I end.

  Definition completion_resources (out : outcome) : iProp Σ :=
    match out with Returned (Completed a) => carry a | _ => emp%I end.

  Definition body_spec (entry : binding Σ Id reason) : iProp Σ :=
    (□ ∀ value w, hold value -∗ runtime w None -∗ run entry value (λ r, ∃ mid,
       ⌜body value w r mid⌝ ∗ transfer r ∗ runtime mid (pending_error r)))%I.

  Definition leave_spec (entry : binding Σ (Id * reason) outcome) : iProp Σ :=
    (□ ∀ saved r w, hold saved -∗ transfer r -∗ runtime w (pending_error r) -∗
       run entry (saved, r) (λ out, ∃ after, ⌜leave_context model saved r w out after⌝ ∗
         completion_resources out ∗ runtime after (pending_error out)))%I.

  Definition context_spec (entry : binding Σ Id outcome) : iProp Σ :=
    (□ ∀ x w, hold x -∗ runtime w None -∗ run entry x (λ out, ∃ after,
       ⌜with_context model body x w out after⌝ ∗
       completion_resources out ∗ runtime after (pending_error out)))%I.

  Variable active : E -> iProp Σ.
  Variable call_exit : binding Σ (Id * reason) (api_result Id E).
  Variable test : binding Σ (E * Id) (api_result bool E).
  Variable finish : binding Σ (Id * E * api_result bool E) unit.

  (* The pending body error moves into the handled-exception state for
     the callback. Its result determines a separate pending indicator. *)
  Definition invoke_exit_spec : iProp Σ :=
    (□ ∀ saved r w, hold saved -∗ runtime w (pending_error r) -∗
      run call_exit (saved, r) (λ reply, ∃ mid,
        ⌜invoke_exit model saved (exit_args model w r) w reply mid⌝ ∗ hold saved ∗
        returned_ref reply ∗
        (match r with Returned _ => emp | Raised e => active e end) ∗
        runtime mid (pending_error reply)))%I.

  Definition test_exit_spec : iProp Σ :=
    (□ ∀ e obj w, active e -∗ hold obj -∗ runtime w None -∗
      run test (e, obj) (λ verdict, ∃ ready,
        ⌜test_exit_result model e obj w verdict ready⌝ ∗ active e ∗
        runtime ready (pending_error verdict)))%I.

  Definition finish_spec : iProp Σ :=
    (□ ∀ saved e verdict w, hold saved -∗ active e -∗ runtime w (pending_error verdict) -∗
      run finish (saved, e, verdict) (λ _, ∃ after,
        let next := pending_error (@resolve_exception A E e verdict) in
        ⌜finish_handling model saved e next w after⌝ ∗ runtime after next))%I.

  (* On the normal path the return value of __exit__ is simply dropped.
     On the exceptional path the saved method stays rooted during truth
     conversion, which may itself fail. *)
  Definition leave_binding : binding Σ (Id * reason) outcome.
  Proof.
    refine {| run := λ args Φ, run call_exit args (λ reply,
      match args.2, reply with
      | Returned a, Returned obj =>
          run discard args.1 (λ _, run discard obj (λ _, Φ (Returned (Completed a))))
      | Returned _, Raised e => run discard args.1 (λ _, Φ (Raised e))
      | Raised e, Returned obj =>
          run test (e, obj) (λ verdict,
            run finish (args.1, e, verdict) (λ _, Φ (resolve_exception e verdict)))
      | Raised e, Raised replacement =>
          run finish (args.1, e, Raised replacement) (λ _, Φ (Raised replacement))
      end) |}.
    iIntros ([saved r] Φ Ψ) "Hcall Hk". iApply (run_wand with "Hcall").
    iIntros (reply) "Hr". destruct r, reply; iApply (run_wand with "Hr"); iIntros (u) "Hu".
    - iApply (run_wand with "Hu"). iIntros (v) "Hv". by iApply "Hk".
    - by iApply "Hk".
    - iApply (run_wand with "Hu"). iIntros (v) "Hv". by iApply "Hk".
    - by iApply "Hk".
  Defined.

  Lemma implement_leave :
    invoke_exit_spec -∗ test_exit_spec -∗ finish_spec -∗ discard_spec -∗
    leave_spec leave_binding.
  Proof.
    iIntros "#Hexit #Htest #Hfinish #Hdrop !>" (saved r w) "Hsaved Hcarry Hw".
    iApply (run_wand call_exit with "(Hexit Hsaved Hw)"). iIntros (reply) "Hr".
    iDestruct "Hr" as (mid Hexit) "(Hsaved & Hreply & Hactive & Hw)".
    destruct r as [a|e], reply as [obj|replacement].
    - iApply (run_wand discard with "(Hdrop Hsaved Hw)"). iIntros (u) "Hu".
      iDestruct "Hu" as (cleanup Hdrop) "Hw".
      iApply (run_wand discard with "(Hdrop Hreply Hw)"). iIntros (v) "Hv".
      iDestruct "Hv" as (after Hobj) "Hw". iExists after. iFrame.
      iPureIntro. exists (Returned obj), mid. split; first done.
      split; first done. by exists cleanup.
    - iApply (run_wand discard with "(Hdrop Hsaved Hw)"). iIntros (u) "Hu".
      iDestruct "Hu" as (after Hdrop) "Hw". iExists after. iFrame.
      iPureIntro. exists (Raised replacement), mid. simpl. auto.
    - iApply (run_wand test with "(Htest Hactive Hreply Hw)"). iIntros (verdict) "Hv".
      iDestruct "Hv" as (ready Htest) "[Hactive Hw]".
      iApply (run_wand finish with "(Hfinish Hsaved Hactive Hw)"). iIntros (u) "Hu".
      iDestruct "Hu" as (after Hfinal) "Hw". iExists after. iFrame "Hw".
      iSplit; last by destruct verdict as [[]|].
      iPureIntro. exists (Returned obj), mid. split; first done.
      exists verdict, ready. done.
    - iPoseProof ("Hfinish" $! saved e (Raised replacement) mid with "Hsaved Hactive Hw") as "Hend".
      iApply (run_wand finish with "Hend"). iIntros (u) "Hu".
      iDestruct "Hu" as (after Hfinal) "Hw". iExists after. iFrame.
      iPureIntro. exists (Raised replacement), mid. simpl. auto.
  Qed.

  Variable start : binding Σ Id pair_result.
  Variable execute : binding Σ Id reason.
  Variable leave : binding Σ (Id * reason) outcome.

  Definition context_binding : binding Σ Id outcome.
  Proof.
    refine {| run := λ x Φ, run start x (λ setup,
      match setup with
      | Raised e => Φ (Raised e)
      | Returned (saved, value) =>
          run execute value (λ r, run leave (saved, r) Φ)
      end) |}.
    iIntros (x Φ Ψ) "Hcall Hk". iApply (run_wand with "Hcall").
    iIntros (setup) "Hs". destruct setup as [[saved value]|e]; last by iApply "Hk".
    iApply (run_wand with "Hs"). iIntros (r) "Hr". iApply (run_wand with "Hr Hk").
  Defined.

  (* The saved exit reference is framed across arbitrary body effects.
     Each completed body path, including a failed assignment, invokes it. *)
  Lemma implement_context :
    pair_spec (enter_context model) start -∗ body_spec execute -∗ leave_spec leave -∗
    context_spec context_binding.
  Proof.
    iIntros "#Hstart #Hbody #Hleave !>" (x w) "Hx Hw".
    iApply (run_wand start with "(Hstart Hx Hw)"). iIntros (setup) "Hs".
    iDestruct "Hs" as (entered Hsetup) "[Hrefs Hw]". destruct setup as [[saved value]|e].
    - iDestruct "Hrefs" as "[Hsaved Hv]".
      iApply (run_wand execute with "(Hbody Hv Hw)"). iIntros (r) "Hr".
      iDestruct "Hr" as (mid Hbody) "[Htransfer Hw]".
      iApply (run_wand leave with "(Hleave Hsaved Htransfer Hw)"). iIntros (out) "Hout".
      iDestruct "Hout" as (after Hexit) "Hrest".
      iExists after. iFrame. iPureIntro. eapply RunBody; eassumption.
    - iExists entered. iFrame. iPureIntro. by apply SetupFailed.
  Qed.
End Manager.

Section Composition.
  Context {Σ : gFunctors} {W Slot E A : Type} `{Countable Id}.
  Variable model : context_model W Id Slot E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable active : E -> iProp Σ.
  Variable body : Id -> W -> api_result A E -> W -> Prop.
  Variable carry : A -> iProp Σ.
  Variable lookup : binding Σ (manager_method * Id) (api_result Id E).
  Variable discard : binding Σ Id unit.
  Variable enter : binding Σ Id (api_result Id E).
  Variable execute : binding Σ Id (api_result A E).
  Variable call_exit : binding Σ (Id * api_result A E) (api_result Id E).
  Variable test : binding Σ (E * Id) (api_result bool E).
  Variable finish : binding Σ (Id * E * api_result bool E) unit.

  (* Combine the seven primitive contracts. The caller supplies no
     separate assumption about the manager as a whole. *)
  Theorem implement_manager :
    method_spec model runtime hold lookup -∗
    discard_spec model runtime hold discard -∗
    invoke_enter_spec model runtime hold enter -∗
    body_spec runtime hold body carry execute -∗
    invoke_exit_spec model runtime hold active call_exit -∗
    test_exit_spec model runtime hold active test -∗
    finish_spec (A := A) model runtime hold active finish -∗
    context_spec model runtime hold body carry
      (context_binding (enter_binding (capture_binding discard lookup) enter discard)
        execute (leave_binding discard call_exit test finish)).
  Proof.
    iIntros "#Hlookup #Hdrop #Henter #Hbody #Hexit #Htest #Hfinish".
    iApply (implement_context with "[] Hbody []").
    - iApply (implement_enter with "[] Henter Hdrop").
      iApply (implement_capture with "Hlookup Hdrop").
    - iApply (implement_leave with "Hexit Htest Hfinish Hdrop").
  Qed.
End Composition.
