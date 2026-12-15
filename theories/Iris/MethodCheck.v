From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Methods Calls TypeChecks MethodCheck.
From SnakeEyes.Iris Require Import Contract Effects Methods Keyed.
Require SnakeEyes.Iris.TypeChecks SnakeEyes.Iris.Guarded.

Section Checker.
  Context {Σ : gFunctors} {W Slot E : Type} `{Countable Id}.
  Variable profile : check_profile W Id Slot E.
  Variable which : type_test.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable ticket : iProp Σ.
  Local Notation model := (method_check_model profile).
  Local Notation methods := (checker_methods profile).
  Local Notation attrs := (method_attrs methods).
  Local Notation object_result := (api_result Id E).
  Local Notation bool_result := (api_result bool E).

  (* A successful entry supplies a recursion ticket. The call
     keeps it until returning, including on an exception. *)
  Variable guard : binding Σ unit (api_result unit E).
  Variable resume : binding Σ unit unit.
  Variable call : Id -> Id -> binding Σ unit object_result.
  Variable test : binding Σ Id bool_result.
  Variable drop : binding Σ Id unit.

  Definition enter_spec := Guarded.acquire_spec runtime (λ _, tt) (λ _, ticket)
    (enter_check profile which) guard.
  Definition leave_spec := Guarded.resume_spec runtime (λ _, tt) (λ _, ticket)
    (leave_check profile which) resume.

  Definition call_spec : iProp Σ :=
    (□ ∀ checker x w, hold checker -∗ hold x -∗ runtime w None -∗
      run_effect runtime (call checker x) tt (call_function methods checker [x]) w
        (λ out _, hold checker ∗ hold x ∗ success_refs hold out))%I.

  Definition test_spec : iProp Σ :=
    (□ ∀ value w, hold value -∗ runtime w None -∗
      run_effect runtime test value (answer_truth profile value) w (λ _ _, hold value))%I.

  Definition drop_spec : iProp Σ :=
    (□ ∀ value w err, hold value -∗ runtime w err -∗ run drop value
      (λ _, ∃ after, ⌜check_release profile value err w after⌝ ∗ runtime after err))%I.

  (* Guarded callbacks and grouped checks have the same lifetime.
     Failed entry skips both the body and the leave operation. *)
  Lemma run_at_depth {R : Type} (body : binding Σ unit (api_result R E)) (action : effect W R E)
      (P : iProp Σ) (Q : api_result R E -> iProp Σ) w :
    enter_spec -∗ leave_spec -∗ P -∗ runtime w None -∗
    (∀ e, P -∗ Q (Raised e)) -∗
    (∀ mid, ⌜enter_check profile which w (Returned tt) mid⌝ -∗ P -∗ runtime mid None -∗
       run_effect runtime body tt action mid (λ out _, Q out)) -∗
    run_effect runtime (chain_binding guard (cleanup_binding body resume)) tt
      (chain (enter_check profile which) (λ _, cleanup (λ _ : unit, leave_check profile which)
        tt action)) w (λ out _, Q out).
  Proof.
    rewrite /run_effect -Guarded.unit_guarded_equiv.
    exact (Guarded.run_guarded runtime (λ _, tt) (λ _, ticket) (enter_check profile which)
      (leave_check profile which) guard resume body tt action P Q w (λ _ _ _ _, eq_refl)).
  Qed.

  Definition guarded_action checker x :=
    chain (enter_check profile which) (λ _, cleanup (λ _ : unit, leave_check profile which)
      tt (call_function methods checker [x])).

  Definition guarded_binding (x : Id) : binding Σ Id object_result.
  Proof.
    refine {| run := λ checker, run
      (chain_binding guard (cleanup_binding (call checker x) resume)) tt |}.
    iIntros (checker Φ Ψ) "Hrun Hk". by iApply (run_wand with "Hrun Hk").
  Defined.

  Lemma run_guarded checker x w :
    enter_spec -∗ leave_spec -∗ call_spec -∗ hold checker -∗ hold x -∗ runtime w None -∗
    run_effect runtime (guarded_binding x) checker (guarded_action checker x) w
      (λ out _, hold checker ∗ hold x ∗ success_refs hold out)%I.
  Proof.
    iIntros "Hguard Hresume #Hcall Hchecker Hx Hw".
    iApply (run_at_depth (call checker x) (call_function methods checker [x]) (hold checker ∗ hold x)%I
      (λ out, hold checker ∗ hold x ∗ success_refs hold out)%I w
      with "Hguard Hresume [$Hchecker $Hx] Hw [] []").
    - iIntros (e) "[$ $]".
    - iIntros (mid _) "[Hchecker Hx] Hw". by iApply ("Hcall" with "Hchecker Hx Hw").
  Qed.

  Definition invoke_binding x :=
    chain_binding (cleanup_binding (guarded_binding x) drop) (cleanup_binding test drop).

  (* Release the bound descriptor result on both exits from the guard.
     Truth conversion starts in the post-release world. A truth error
     is already pending when the answer is released. *)
  Lemma run_invoke checker x w :
    enter_spec -∗ leave_spec -∗ call_spec -∗ test_spec -∗ drop_spec -∗
    hold checker -∗ hold x -∗ runtime w None -∗
    run_effect runtime (invoke_binding x) checker (TypeChecks.invoke model which checker x) w
      (λ _ _, hold x).
  Proof.
    iIntros "Hguard Hresume Hcall #Htest #Hdrop Hchecker Hx Hw".
    iPoseProof (run_guarded with "Hguard Hresume Hcall Hchecker Hx Hw") as "H".
    iAssert (run_effect runtime (cleanup_binding (guarded_binding x) drop) checker
      (cleanup (check_release profile) checker (guarded_action checker x)) w
      (λ out _, hold x ∗ success_refs hold out)%I) with "[H]" as "H".
    { iApply (run_cleanup with "H []"). iIntros (out mid _) "[Hchecker Hrefs] Hw".
      iApply (run_wand with "(Hdrop Hchecker Hw)"). iIntros (_) "H".
      iDestruct "H" as (after Hdrop) "Hw". iExists after. by iFrame. }
    iApply (run_chain runtime _ _ _ _ (λ answer, cleanup (check_release profile) answer
      (answer_truth profile answer)) w _ (λ _ _, hold x) with "H [] []").
    - iIntros (e after _) "[$ _]".
    - iIntros (answer mid _) "[Hx Hanswer] Hw".
      iApply (run_cleanup with "(Htest Hanswer Hw) [Hx]").
      iIntros (out last _) "Hanswer Hw".
      iApply (run_wand with "(Hdrop Hanswer Hw)"). iIntros (_) "H".
      iDestruct "H" as (after Hdrop) "Hw". iExists after. by iFrame.
  Qed.

  Definition receiver p obj := (⌜p = obj⌝ ∗ hold obj)%I.

  Variable read : binding Σ Id (option Id).
  Variable get : Id -> binding Σ Id object_result.
  Variable fallback : binding Σ (Id * Id) bool_result.

  Definition lookup_spec : iProp Σ :=
    (□ ∀ target w, hold target -∗ runtime w None -∗ run read target
      (λ found, ⌜find_checker profile which w target = found⌝ ∗ hold target ∗ runtime w None))%I.

  Definition descriptors_spec : iProp Σ :=
    (□ ∀ d, getter_spec methods runtime receiver hold (checker_name which) d (get d))%I.

  Definition fallback_spec : iProp Σ :=
    (□ ∀ x target w, ⌜route model which x target w = PlainType ∨
        (route model which x target w = SpecialCheck ∧ find_checker profile which w target = None)⌝ -∗
      hold x -∗ hold target -∗ runtime w None -∗
      run_effect runtime fallback (x,target) (ordinary model which x target) w
        (λ _ _, hold x ∗ hold target))%I.

  (* Lookup does not run a getter. Binding the selected object can run
     Python code. The result is already bound, so x is the sole actual
     argument when the checker is called. *)
  Lemma run_found x target w d :
    find_checker profile which w target = Some d ->
    descriptors_spec -∗ enter_spec -∗ leave_spec -∗ call_spec -∗ test_spec -∗ drop_spec -∗
    hold x -∗ hold target -∗ runtime w None -∗
    run_effect runtime (chain_binding (get d) (invoke_binding x)) target
      (chain (descriptor_value attrs d target)
        (λ checker, TypeChecks.invoke model which checker x)) w (λ _ _, hold x ∗ hold target)%I.
  Proof.
    iIntros (Hfound) "#Hget Hguard Hresume Hcall Htest Hdrop Hx Htarget Hw".
    iPoseProof ("Hget" $! d target target w with "[] [Htarget] Hw") as "H".
    { done. } { by iFrame. }
    iPoseProof (run_effect_frame _ _ _ _ _ _ (hold x) with "Hx H") as "H".
    iApply (run_chain with "H [] [Hguard Hresume Hcall Htest Hdrop]").
    - iIntros (e after _) "[$ [[_ $] _]]".
    - iIntros (checker mid _) "[Hx [[_ Htarget] Hchecker]] Hw".
      iPoseProof (run_invoke with "Hguard Hresume Hcall Htest Hdrop Hchecker Hx Hw") as "H".
      iApply (run_effect_wand with "H [Htarget]"). iIntros (out after _) "Hx". by iFrame.
  Qed.

  Definition special_binding : binding Σ (Id * Id) bool_result.
  Proof.
    refine {| run := λ a Φ, run read a.2 (λ found,
      match found with
      | None => run fallback a Φ
      | Some d => run (chain_binding (get d) (invoke_binding a.1)) a.2 Φ
      end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros ([d|]) "H"; by iApply (run_wand with "H Hk").
  Defined.

  Lemma run_special x target w :
    route model which x target w = SpecialCheck ->
    lookup_spec -∗ descriptors_spec -∗ fallback_spec -∗
    enter_spec -∗ leave_spec -∗ call_spec -∗ test_spec -∗ drop_spec -∗
    hold x -∗ hold target -∗ runtime w None -∗
    run_effect runtime special_binding (x,target) (special model which x target) w
      (λ _ _, hold x ∗ hold target)%I.
  Proof.
    iIntros (Hroute) "#Hread Hget #Hfallback Hguard Hresume Hcall Htest Hdrop Hx Htarget Hw".
    iApply (run_wand read with "(Hread Htarget Hw)"). iIntros (found) "(%Hfound & Htarget & Hw)".
    destruct found as [d|].
    - iPoseProof (run_found x target w d Hfound with
        "Hget Hguard Hresume Hcall Htest Hdrop Hx Htarget Hw") as "H".
      iApply (run_wand with "H"). iIntros (out) "H".
      iDestruct "H" as (after Hstep) "[Hrefs Hw]". iExists after. iFrame. iPureIntro.
      by apply (special_method profile which x target w out after d).
    - iPoseProof ("Hfallback" $! x target w with "[] Hx Htarget Hw") as "H".
      { iPureIntro. by right. }
      iApply (run_wand with "H"). iIntros (out) "H".
      iDestruct "H" as (after Hstep) "[Hrefs Hw]". iExists after. iFrame. iPureIntro.
      by apply (special_missing profile which x target w out after).
  Qed.

  Variable child : binding Σ (Id * Id) bool_result.
  Definition child_spec :=
    Iris.TypeChecks.test_spec (method_calls profile) runtime receiver which child.

  (* A grouped check needs temporary access to each member. These
     loans last across earlier callbacks, while the method contents
     are looked up afresh in the world of the current member. *)
  Definition member_loans (entries : list Id) := ([∗ list] entry ∈ entries, hold entry)%I.

  Fixpoint visit x (entries : list Id) (Φ : bool_result -> iProp Σ) :=
    match entries with
    | [] => Φ (Returned false)
    | entry :: rest => run child (x,entry) (λ out,
        match out with
        | Returned false => visit x rest Φ
        | _ => Φ out
        end)
    end.

  Definition members_binding (x : Id) (entries : list Id) : binding Σ unit bool_result.
  Proof.
    refine {| run := λ _, visit x entries |}.
    intros u Φ Ψ. induction entries as [|entry rest IH]; iIntros "Hrun Hk".
    - by iApply "Hk".
    - iApply (run_wand child with "Hrun"). iIntros ([[|]|e]) "H".
      + by iApply "Hk".
      + by iApply (IH with "H Hk").
      + by iApply "Hk".
  Defined.

  Lemma run_members x entries w :
    child_spec -∗ hold x -∗ member_loans entries -∗ runtime w None -∗
    run_effect runtime (members_binding x entries) tt (check_list model which x entries) w
      (λ _ _, hold x ∗ member_loans entries)%I.
  Proof.
    revert w. induction entries as [|entry rest IH]; intros w; iIntros "#Hchild Hx Hmembers Hw".
    - iExists w. iFrame. iPureIntro. constructor.
    - iDestruct "Hmembers" as "[Hentry Hrest]".
      iApply (run_keyed runtime receiver receiver _ _ child x entry x entry w _
        with "Hchild [Hx] [Hentry] Hw"); [done|by iFrame|by iFrame|].
      iIntros ([[|]|e] mid Hstep) "[_ Hx] [_ Hentry] Hw".
      + iExists mid. iFrame. iPureIntro. by apply Stop.
      + iPoseProof (IH mid with "Hchild Hx Hrest Hw") as "H".
        iApply (run_wand (members_binding x rest) tt with "H"). iIntros (out) "H".
        iDestruct "H" as (after Hsteps) "[[Hx Hrest] Hw]". iExists after. iFrame.
        iPureIntro. eapply More; eassumption.
      + iExists mid. iFrame. iPureIntro. by apply Stop.
  Qed.

  Definition group_binding x entries :=
    chain_binding guard (cleanup_binding (members_binding x entries) resume).

  Lemma run_group x entries w :
    child_spec -∗ enter_spec -∗ leave_spec -∗
    hold x -∗ member_loans entries -∗ runtime w None -∗
    run_effect runtime (group_binding x entries) tt (member_step profile which x entries) w
      (λ _ _, hold x ∗ member_loans entries)%I.
  Proof.
    iIntros "Hchild Hguard Hresume Hx Hentries Hw".
    iApply (run_at_depth (members_binding x entries) (check_list model which x entries)
      (hold x ∗ member_loans entries)%I (λ _, hold x ∗ member_loans entries)%I w
      with "Hguard Hresume [$Hx $Hentries] Hw [] [Hchild]").
    - by iIntros (e) "HP".
    - iIntros (mid _) "[Hx Hentries] Hw". by iApply (run_members with "Hchild Hx Hentries Hw").
  Qed.

  Variable select : binding Σ (Id * Id) (check_route Id).

  Definition selected_hold target (branch : check_route Id) : iProp Σ :=
    match branch with
    | Grouped entries => (member_loans entries ∗ (member_loans entries -∗ hold target))%I
    | _ => hold target
    end.

  Definition select_spec : iProp Σ :=
    (□ ∀ x target w, hold x -∗ hold target -∗ runtime w None -∗
      run select (x,target) (λ branch, ⌜route model which x target w = branch⌝ ∗
        hold x ∗ selected_hold target branch ∗ runtime w None))%I.

  Definition dispatch_binding : binding Σ (Id * Id) bool_result.
  Proof.
    refine {| run := λ a Φ, run select a (λ branch,
      match branch with
      | ExactInstance => Φ (Returned true)
      | PlainType => run fallback a Φ
      | Grouped entries => run (group_binding a.1 entries) tt Φ
      | SpecialCheck => run special_binding a Φ
      end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand select with "H").
    iIntros ([| |entries|]) "H"; [by iApply "Hk"| | |]; by iApply (run_wand with "H Hk").
  Defined.

  (* One dispatch layer, conditional on the recursively called entry.
     Only the grouped branch uses child_spec, once per visited member. *)
  Theorem implement_test :
    select_spec -∗ lookup_spec -∗ descriptors_spec -∗ fallback_spec -∗
    enter_spec -∗ leave_spec -∗ call_spec -∗ test_spec -∗ drop_spec -∗ child_spec -∗
    Iris.TypeChecks.test_spec (method_calls profile) runtime receiver which dispatch_binding.
  Proof.
    iIntros "#Hselect #Hread #Hget #Hfallback #Hguard #Hresume #Hcall #Htest #Hdrop #Hchild !>"
      (p q x target w _) "[-> Hx] [-> Htarget] Hw".
    iApply (run_wand select with "(Hselect Hx Htarget Hw)").
    iIntros ([| |entries|]) "(%Hroute & Hx & Htarget & Hw)".
    - iExists w. iFrame. iSplit; last done. iPureIntro. by apply Exact.
    - iPoseProof ("Hfallback" $! x target w with "[] Hx Htarget Hw") as "H"; first by iLeft.
      iApply (run_wand with "H"). iIntros (out) "H".
      iDestruct "H" as (after Hstep) "[[Hx Htarget] Hw]". iExists after. iFrame.
      iSplit; last done. iPureIntro. by apply Ordinary.
    - iDestruct "Htarget" as "[Hentries Hclose]".
      iPoseProof (run_group x entries w with "Hchild Hguard Hresume Hx Hentries Hw") as "H".
      iApply (run_wand with "H"). iIntros (out) "H".
      iDestruct "H" as (after Hstep) "[[Hx Hentries] Hw]".
      iDestruct ("Hclose" with "Hentries") as "Htarget". iExists after. iFrame.
      iSplit; last done. iPureIntro. by apply (grouped_check profile which x target w out after entries).
    - iPoseProof (run_special x target w Hroute with
        "Hread Hget Hfallback Hguard Hresume Hcall Htest Hdrop Hx Htarget Hw") as "H".
      iApply (run_wand with "H"). iIntros (out) "H".
      iDestruct "H" as (after Hstep) "[[Hx Htarget] Hw]". iExists after. iFrame.
      iSplit; last done. iPureIntro. by apply Special.
  Qed.
End Checker.
