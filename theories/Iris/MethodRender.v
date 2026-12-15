From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Guarded Text Codecs Methods
  MethodProbe MethodArithmetic Representation MethodRender.
From SnakeEyes.Iris Require Import Contract Argument Effects Methods MethodComparison
  MethodInvocation MethodProbe RootedOperation Publication Guarded
  OperatorPhase ObjectCall Loan.
Require SnakeEyes.Iris.Reference.
Require SnakeEyes.Iris.Representation.

Section Rendering.
  Context {Σ : gFunctors} {W Slot E : Type} `{Countable Id}.
  Variable profile : render_profile W Id Slot E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable captured : method_target Id -> iProp Σ.
  Local Notation base := (defaults profile).
  Local Notation model := (method_render profile).
  Local Notation m := (MethodRender.methods profile).
  Local Notation result := (api_result Id E).
  Local Notation value := (binding Σ Id result).
  Local Notation refs := (success_refs hold).

  (* Clearing the lookup error can release objects and reenter Python.
     Only the receiver's independent loan is framed around it. *)
  Definition clear_spec (clear : binding Σ unit unit) : iProp Σ :=
    (□ ∀ e w, runtime w (Some e) -∗ run clear tt (λ _,
       ∃ after, ⌜clear_lookup profile e w after⌝ ∗ runtime after None))%I.

  Definition repr_recovery (clear : binding Σ unit unit) (fallback : value)
      : binding Σ (Id * option E) result.
  Proof.
    refine {| run := λ a Φ, match a.2 with
      | None => run fallback a.1 Φ
      | Some _ => run clear tt (λ _, run fallback a.1 Φ)
      end |}.
    iIntros ([x [e|]] Φ Ψ) "H Hk".
    - iApply (run_wand clear with "H"). iIntros (_) "H". by iApply (run_wand with "H Hk").
    - by iApply (run_wand fallback with "H Hk").
  Defined.

  Lemma implement_repr_recovery clear fallback :
    clear_spec clear -∗ rooted_operation runtime hold (invoke_method base DefaultRepr) fallback -∗
    unresolved_spec runtime hold (unresolved profile ReprMethod) (repr_recovery clear fallback).
  Proof.
    iIntros "#Hclear #Hfallback !>" (x [e|] w) "Hx Hw".
    - iApply (run_wand clear with "(Hclear Hw)"). iIntros (_) "H".
      iDestruct "H" as (mid Hclear) "Hw".
      iApply (run_wand fallback with "(Hfallback Hx Hw)"). iIntros (out) "H".
      iDestruct "H" as (after Hdefault) "[Hrefs Hw]". iExists after. iFrame.
      iPureIntro. by exists mid.
    - by iApply ("Hfallback" with "Hx Hw").
  Qed.

  Definition str_recovery (missing : value) : binding Σ (Id * option E) result.
  Proof.
    refine {| run := λ a Φ, match a.2 with
      | None => run missing a.1 Φ
      | Some e => Φ (Raised e)
      end |}.
    iIntros ([x [e|]] Φ Ψ) "H Hk"; [by iApply "Hk"|by iApply (run_wand missing with "H Hk")].
  Defined.

  Lemma implement_str_recovery missing :
    rooted_operation runtime hold (λ x, reject (absent profile StrSlot x)) missing -∗
    unresolved_spec runtime hold (unresolved profile StringMethod) (str_recovery missing).
  Proof.
    iIntros "#Hmissing !>" (x [e|] w) "Hx Hw".
    - iExists w. by iFrame.
    - by iApply ("Hmissing" with "Hx Hw").
  Qed.

  Lemma implement_text_probe slot read prepare call drop missing :
    special_read_spec m runtime hold (text_name slot) read -∗
    (□ ∀ d, prepare_spec m runtime (logical_receiver hold) captured (text_name slot) d (prepare d)) -∗
    target_call_spec m runtime hold captured [] call -∗ target_drop_spec m runtime captured drop -∗
    unresolved_spec runtime hold (unresolved profile slot) missing -∗
    rooted_operation runtime hold (text_probe profile slot)
      (probe_binding read prepare (invoke_empty_binding call drop) missing).
  Proof.
    iIntros "#Hr #Hp #Hc #Hd #Hm".
    iApply (implement_probe m runtime hold captured (text_name slot) with "Hr Hp [] Hm").
    by iApply (implement_invoke_empty m with "Hc Hd").
  Qed.

  Lemma implement_text_method {D} (depth : W -> D) permit slot guard resume body :
    (forall x, balanced_by depth (text_probe profile slot x)) ->
    acquire_spec runtime depth permit (enter_display profile slot) guard -∗
    resume_spec runtime depth permit (leave_display profile slot) resume -∗
    rooted_operation runtime hold (text_probe profile slot) body -∗
    rooted_operation runtime hold (text_method profile slot) (guarded_binding guard resume body).
  Proof.
    intros Hbalance. iIntros "#Hguard #Hresume #Hbody !>" (x w) "Hx Hw".
    iApply (run_guarded runtime depth permit _ _ guard resume body x
      (text_probe profile slot x) (hold x) (λ out, hold x ∗ refs out)%I w (Hbalance x)
      with "Hguard Hresume Hx Hw [] []").
    - iIntros (e) "Hx". by iFrame.
    - iIntros (mid _) "Hx Hw". by iApply ("Hbody" with "Hx Hw").
  Qed.

  (* Validation consumes the callback's new reference. Only a valid
     result is passed on to the caller. On a mismatch the runtime
     installs the exception before dropping the invalid object. *)
  Definition inspect_spec op (inspect : binding Σ Id bool) : iProp Σ :=
    (□ ∀ obj w, hold obj -∗ runtime w None -∗ run inspect obj (λ good,
       ⌜good = true ↔ expected model op w obj⌝ ∗ hold obj ∗ runtime w None))%I.

  Definition report_spec op (report : binding Σ Id E) : iProp Σ :=
    (□ ∀ obj w, ⌜~ expected model op w obj⌝ -∗ hold obj -∗ runtime w None -∗
       run report obj (λ e, ∃ mid, ⌜type_error profile op obj w e mid⌝ ∗
         hold obj ∗ runtime mid (Some e)))%I.

  Definition release_spec (release : binding Σ Id unit) : iProp Σ :=
    (□ ∀ obj e w, hold obj -∗ runtime w (Some e) -∗ run release obj
      (λ _, ∃ after, ⌜release_answer profile obj (Some e) w after⌝ ∗ runtime after (Some e)))%I.

  Definition validation_spec op (entry : value) : iProp Σ :=
    (□ ∀ obj w, hold obj -∗ runtime w None -∗
      run_effect runtime entry obj (validate model op obj) w (λ out _, refs out))%I.

  Definition validation_binding (inspect : binding Σ Id bool) (report : binding Σ Id E)
      (release : binding Σ Id unit) : value.
  Proof.
    refine {| run := λ obj Φ, run inspect obj (λ good, if good then Φ (Returned obj)
      else run report obj (λ e, run release obj (λ _, Φ (Raised e)))) |}.
    iIntros (obj Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros ([]) "H"; first by iApply "Hk".
    iApply (run_wand with "H"). iIntros (e) "H".
    iApply (run_wand with "H"). iIntros (_) "H". by iApply "Hk".
  Defined.

  Lemma implement_validation op inspect report release :
    inspect_spec op inspect -∗ report_spec op report -∗ release_spec release -∗
    validation_spec op (validation_binding inspect report release).
  Proof.
    iIntros "#Hi #Hr #Hd !>" (obj w) "Ho Hw".
    iApply (run_wand inspect with "(Hi Ho Hw)"). iIntros (good) "(%Htest & Ho & Hw)".
    destruct good.
    - iExists w. iFrame. iPureIntro. apply Valid. by apply Htest.
    - assert (Hbad : ~ expected model op w obj) by (intros Hgood; by apply Htest in Hgood).
      iApply (run_wand report with "(Hr [//] Ho Hw)"). iIntros (e) "H".
      iDestruct "H" as (mid Hreport) "[Ho Hw]".
      iApply (run_wand release with "(Hd Ho Hw)"). iIntros (_) "H".
      iDestruct "H" as (after Hdrop) "Hw". iExists after. iFrame.
      iPureIntro. apply Wrong; first done. by exists mid.
  Qed.

  Lemma implement_checked_call op raw check :
    rooted_operation runtime hold (invoke_method model op) raw -∗ validation_spec op check -∗
    rooted_operation runtime hold (checked_call model op) (chain_binding raw check).
  Proof.
    iIntros "#Hraw #Hcheck !>" (x w) "Hx Hw".
    iApply (run_chain runtime raw check x (invoke_method model op x) (validate model op)
      w (λ out _, hold x ∗ refs out)%I (λ out _, hold x ∗ refs out)%I
      with "(Hraw Hx Hw) [] []").
    - by iIntros (e after _) "H".
    - iIntros (obj mid _) "[Hx Ho] Hw".
      by iApply (run_effect_frame with "Hx (Hcheck Ho Hw)").
  Qed.

  (* Use the actual world after signal checking to choose the route.
     A representation slot can have changed while a signal ran. *)
  Definition route_spec slot (choose : binding Σ Id display_route) : iProp Σ :=
    (□ ∀ x w, hold x -∗ runtime w None -∗ run choose x (λ route,
      ⌜route = select_display profile slot x w⌝ ∗ hold x ∗ runtime w None))%I.

  Definition routes_spec slot (routes : display_route -> value) : iProp Σ :=
    (□ ∀ route x w, ⌜select_display profile slot x w = route⌝ -∗ hold x -∗ runtime w None -∗
      run_effect runtime (routes route) x (selected_display profile route x) w
        (λ out _, hold x ∗ refs out))%I.

  Definition dispatch_binding (choose : binding Σ Id display_route)
      (routes : display_route -> value) : value.
  Proof.
    refine {| run := λ x Φ, run choose x (λ route, run (routes route) x Φ) |}.
    iIntros (x Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros (route) "H". by iApply (run_wand with "H Hk").
  Defined.

  Lemma implement_display_body slot choose routes :
    route_spec slot choose -∗ routes_spec slot routes -∗
    rooted_operation runtime hold (display_body profile slot) (dispatch_binding choose routes).
  Proof.
    iIntros "#Hchoose #Hroutes !>" (x w) "Hx Hw".
    iApply (run_wand choose with "(Hchoose Hx Hw)"). iIntros (route) "(-> & Hx & Hw)".
    by iApply ("Hroutes" with "[//] Hx Hw").
  Qed.

  Lemma repr_routes routes :
    rooted_operation runtime hold (checked_call model ReprSlot) (routes (InvokeText ReprMethod)) -∗
    rooted_operation runtime hold (checked_call model DefaultRepr) (routes DefaultText) -∗
    routes_spec ReprMethod routes.
  Proof.
    iIntros "#Hrepr #Hdefault !>" (route x w <-) "Hx Hw".
    rewrite /select_display. destruct (has_repr base w x).
    - by iApply ("Hrepr" with "Hx Hw").
    - by iApply ("Hdefault" with "Hx Hw").
  Qed.

  Lemma str_routes routes :
    rooted_operation runtime hold (λ x, succeed x) (routes ExactText) -∗
    rooted_operation runtime hold (checked_call model StrSlot) (routes (InvokeText StringMethod)) -∗
    rooted_operation runtime hold (λ x, repr_call model (Some x)) (routes FallbackRepr) -∗
    routes_spec StringMethod routes.
  Proof.
    iIntros "#Hretain #Hstr #Hrepr !>" (route x w <-) "Hx Hw".
    rewrite /select_display. destruct (exact_string (strings (codecs base)) w x).
    - by iApply ("Hretain" with "Hx Hw").
    - destruct (has_str base w x); [by iApply ("Hstr" with "Hx Hw")|by iApply ("Hrepr" with "Hx Hw")].
  Qed.

  Definition retain_binding (retain : binding Σ Id unit) : value.
  Proof.
    refine {| run := λ x Φ, run retain x (λ _, Φ (Returned x)) |}.
    iIntros (x Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (_) "H". by iApply "Hk".
  Defined.

  Lemma implement_retain retain :
    Iris.Reference.retain_spec runtime (λ x a, ⌜a = Some x⌝ ∗ hold x)%I
      (λ _ x, hold x) retain -∗
    rooted_operation runtime hold (λ x, succeed x) (retain_binding retain).
  Proof.
    iIntros "#Hretain !>" (x w) "Hx Hw".
    iApply (run_wand retain with "(Hretain [Hx] Hw)"); first by iFrame.
    iIntros (_) "([_ Hx] & Ho & Hw)". iExists w. by iFrame.
  Qed.

  Definition signal_spec (signal : binding Σ unit (api_result unit E)) : iProp Σ :=
    (□ ∀ w, runtime w None -∗ run_effect runtime signal tt (check_signals base) w (λ _ _, emp))%I.

  Definition null_spec (missing : binding Σ unit result) : iProp Σ :=
    (□ ∀ w, runtime w None -∗ run_effect runtime missing tt
      (build (strings (codecs base)) null_text) w (λ out _, refs out))%I.

  Definition display_binding (signal : binding Σ unit (api_result unit E))
      (body : value) (missing : binding Σ unit result) : binding Σ (option Id) result :=
    dependent_binding (λ a, reindex_binding (chain_binding signal
      (reindex_binding (optional_binding body missing) (λ _ : unit, a))) (λ _, tt)).

  Lemma implement_display slot signal body missing :
    signal_spec signal -∗ rooted_operation runtime hold (display_body profile slot) body -∗
    null_spec missing -∗
    loan_operation runtime (accepted_ref hold) hold (render model (display slot))
      (display_binding signal body missing).
  Proof.
    iIntros "#Hsignal #Hbody #Hmissing !>" (a w) "Ha Hw".
    iPoseProof (run_effect_frame _ _ _ _ _ _ (accepted_ref hold a)
      with "Ha (Hsignal Hw)") as "H".
    iApply (run_wand (display_binding signal body missing) a _
      (λ out, ∃ after, ⌜render model (display slot) a w out after⌝ ∗
        (accepted_ref hold a ∗ refs out) ∗ runtime after (pending out))%I with "[H]").
    - iApply (run_chain runtime signal
        (reindex_binding (optional_binding body missing) (λ _ : unit, a))
        tt (check_signals base) (λ _, optional_body profile slot a)
        w _ (λ out _, accepted_ref hold a ∗ refs out)%I with "H [] []").
      + by iIntros (e after _) "H".
      + iIntros ([] mid _) "[Ha _] Hw". destruct a as [x|].
        * by iApply ("Hbody" with "Ha Hw").
        * by iApply (run_effect_frame with "Ha (Hmissing Hw)").
    - iIntros (out) "H". iDestruct "H" as (after Hstep) "[Hrefs Hw]".
      iExists after. iFrame. iPureIntro. by apply after_signals.
  Qed.

  Lemma repr_fallback render_repr :
    loan_operation runtime (accepted_ref hold) hold (render model Repr) render_repr -∗
    rooted_operation runtime hold (λ x, repr_call model (Some x))
      (reindex_binding render_repr Some).
  Proof.
    iIntros "#Hrepr !>" (x w) "Hx Hw". by iApply ("Hrepr" $! (Some x) w with "Hx Hw").
  Qed.

  Lemma publish_display {P V Handle} (argument : P -> option Id -> iProp Σ)
      resolve denotes (owns : Handle -> Id -> iProp Σ) (publish : binding Σ result V)
      slot entry :
    loan_spec runtime argument (accepted_ref hold) resolve -∗
    publication_spec runtime hold denotes owns publish -∗
    loan_operation runtime (accepted_ref hold) hold (render model (display slot)) entry -∗
    Iris.Representation.render_spec model runtime argument (display slot)
      (owned_binding denotes owns (loan_binding resolve (publish_binding entry publish))).
  Proof. exact (publish_loan runtime argument (accepted_ref hold) hold resolve denotes owns
    publish (render model (display slot)) entry). Qed.
End Rendering.
