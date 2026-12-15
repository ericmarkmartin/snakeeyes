From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Number Calls Mutation HashProbe.
From SnakeEyes.Iris Require Import Contract Effects Publication LengthConversion Comparison Loop.

Section Probe.
  Context {Σ : gFunctors} {W O P E : Type} {maximum : Z} `{EqDecision O}.
  Variable m : probe_protocol W O P E maximum.
  Variable kind : table_kind.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable valid : W -> O -> Prop.
  Local Notation hash := (hash_value maximum).
  Local Notation input := (O * O * hash)%type.
  Local Notation state := (input * P)%type.
  Local Notation ticket := (state * nat * nat * O * bool)%type.
  Local Notation decision := (probe_result O P).
  Local Notation result := (api_result (option (O * O)) E).
  Local Notation step := (api_result decision E).
  Local Notation probe_entry := (binding Σ state step).
  Local Notation root := (logical_handle hold).
  Local Notation reached x key := (reachable m kind x key valid).
  Local Notation review x key := (reviewed m kind x key valid).
  Local Notation whole x key := (probe m kind x key).
  Local Notation action x key := (probe_step m kind x key).

  Definition candidate (choice : probe_plan O P) : iProp Σ :=
    match choice with CompareResident _ _ resident => hold resident | _ => emp%I end.

  (* Capture the resident before any callback. An immediate result
     has no extra reference, even when the resident is the query key. *)
  Definition read_spec (read : binding Σ state (probe_plan O P)) : iProp Σ :=
    (□ ∀ x key h pos w, ⌜reached x key h pos w⌝ -∗
      hold x -∗ hold key -∗ runtime w None -∗
      run read (x,key,h,pos) (λ choice, ⌜choice = plan m kind x key h pos w⌝ ∗
        hold x ∗ hold key ∗ candidate choice ∗ runtime w None))%I.

  Definition confirm_spec (confirm : binding Σ ticket decision) : iProp Σ :=
    (□ ∀ x key h pos stamp index resident b w,
      ⌜review x key h pos stamp index resident b w⌝ -∗
      hold x -∗ hold key -∗ runtime w None -∗
      run confirm ((x,key,h,pos),stamp,index,resident,b) (λ next,
        ⌜next = resume m kind x h pos stamp index resident b w⌝ ∗
        hold x ∗ hold key ∗ runtime w None))%I.

  Definition collision_binding (read : binding Σ state (probe_plan O P))
      (compare : binding Σ (O * O * Calls.comparison) (api_result bool E))
      (drop : binding Σ O unit) (confirm : binding Σ ticket decision) : probe_entry.
  Proof.
    refine {| run := λ a Φ, run read a (λ choice, match choice with
    | Immediate next => Φ (Returned next)
    | CompareResident stamp i resident => run compare (resident,a.1.1.2,Equal) (λ out,
        run drop resident (λ _, match out with
        | Raised e => Φ (Raised e)
        | Returned b => run confirm (a,stamp,i,resident,b) (λ next, Φ (Returned next))
        end))
    end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand read with "H").
    iIntros ([next|stamp i resident]) "H"; first by iApply "Hk".
    iApply (run_wand compare with "H"). iIntros (out) "H".
    iApply (run_wand drop with "H"). iIntros (u) "H". destruct out as [b|e].
    - iApply (run_wand confirm with "H"). iIntros (next) "H". by iApply "Hk".
    - by iApply "Hk".
  Defined.

  Definition probe_spec (entry : probe_entry) : iProp Σ :=
    (□ ∀ x key h pos w, ⌜reached x key h pos w⌝ -∗
      hold x -∗ hold key -∗ runtime w None -∗
      run_effect runtime entry (x,key,h,pos) (action x key h pos) w
        (λ _ _, hold x ∗ hold key))%I.

  (* Release the candidate before checking the saved ticket. After
     that point the identity is a token only. Revalidation cannot
     dereference a stale candidate or rely on its earlier value. *)
  Lemma implement_probe read compare drop confirm :
    read_spec read -∗ generic_rich_bool_spec (comparison m) runtime root eq compare -∗
    drop_value_spec runtime hold (release_key m) drop -∗ confirm_spec confirm -∗
    probe_spec (collision_binding read compare drop confirm).
  Proof.
    iIntros "#Hread #Hcmp #Hdrop #Hconfirm !>" (x key h pos w Hreach) "Hx Hkey Hw".
    iPoseProof ("Hread" $! x key h pos w with "[//] Hx Hkey Hw") as "H".
    iApply (run_wand read with "H"). iIntros (choice) "(-> & Hx & Hkey & Hr & Hw)".
    rewrite /probe_step. destruct (plan m kind x key h pos w) as [next|stamp i resident] eqn:Hplan.
    - iExists w. by iFrame.
    - iPoseProof ("Hcmp" $! resident key Equal resident key Equal w
        with "[//] [Hr] [Hkey] Hw") as "H"; [by iFrame|by iFrame|].
      iApply (run_wand compare with "H"). iIntros (answer) "H".
      iDestruct "H" as (mid Hcmp) "([[_ Hr] [_ Hkey]] & Hw)".
      iApply (run_wand drop with "(Hdrop Hr Hw)"). iIntros (u) "H".
      iDestruct "H" as (after Hdrop) "Hw".
      have Htest : collision m key resident w answer after by exists mid.
      destruct answer as [b|e].
      + iPoseProof ("Hconfirm" $! x key h pos stamp i resident b after
          with "[] Hx Hkey Hw") as "H"; first by iPureIntro; exists w.
        iApply (run_wand confirm with "H"). iIntros (next) "(-> & Hx & Hkey & Hw)".
        iExists after. iFrame. iPureIntro. by exists (Returned b), after.
      + iExists after. iFrame. iPureIntro. by exists (Raised e), after.
  Qed.

  Definition probe_loop (entry : probe_entry) : binding Σ state (state + result).
  Proof.
    refine {| run := λ a Φ, run entry a (λ out, match out with
    | Returned (inl pos) => Φ (inl (a.1,pos))
    | Returned (inr hit) => Φ (inr (Returned hit))
    | Raised e => Φ (inr (Raised e))
    end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros ([[pos|hit]|e]) "H"; by iApply "Hk".
  Defined.

  Definition probe_input (a : state) w : iProp Σ :=
    (⌜reached a.1.1.1 a.1.1.2 a.1.2 a.2 w⌝ ∗
      hold a.1.1.1 ∗ hold a.1.1.2 ∗ runtime w None)%I.
  Definition probe_output (a : state) w (out : result) : iProp Σ :=
    (∃ after, ⌜whole a.1.1.1 a.1.1.2 a.1.2 a.2 w out after⌝ ∗
      hold a.1.1.1 ∗ hold a.1.1.2 ∗ runtime after (pending out))%I.

  Lemma implement_probe_loop entry :
    probe_spec entry -∗ loop_step (probe_loop entry) probe_input probe_output.
  Proof.
    iIntros "#Hentry !>" ([[[x key] h] pos] w) "(%Hreach & Hx & Hkey & Hw)".
    iPoseProof ("Hentry" $! x key h pos w with "[//] Hx Hkey Hw") as "H".
    iApply (run_wand entry with "H"). iIntros (out) "H".
    iDestruct "H" as (mid Hstep) "([Hx Hkey] & Hw)". destruct out as [[pos'|hit]|e].
    - iExists mid. iSplitL "Hx Hkey Hw".
      + rewrite /probe_input /=. iFrame. iPureIntro. eapply ContinuedProbe; eassumption.
      + iIntros (out) "H". iDestruct "H" as (after Htail) "(Hx & Hkey & Hw)".
        iExists after. iFrame. iPureIntro. eapply ProbeAgain; eassumption.
    - iExists mid. iFrame. iPureIntro. by apply ProbeDone.
    - iExists mid. iFrame. iPureIntro. by apply ProbeError.
  Qed.

  Definition start_spec (start : binding Σ input P) : iProp Σ :=
    (□ ∀ x key h w, ⌜valid w x⌝ -∗ hold x -∗ hold key -∗ runtime w None -∗
      run start (x,key,h) (λ pos, ⌜pos = first m kind x h w⌝ ∗
        hold x ∗ hold key ∗ runtime w None))%I.

  Definition known_binding (start : binding Σ input P) (body : binding Σ state result)
      : binding Σ input result.
  Proof.
    refine {| run := λ a Φ, run start a (λ pos, run body (a,pos) Φ) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (pos) "H".
    by iApply (run_wand with "H Hk").
  Defined.

  Definition known_spec (lookup : binding Σ input result) : iProp Σ :=
    (□ ∀ x key h w, ⌜valid w x⌝ -∗ hold x -∗ hold key -∗ runtime w None -∗
      run_effect runtime lookup (x,key,h) (known_hash m kind x key h) w
        (λ _ _, hold x ∗ hold key))%I.

  Lemma implement_known start entry body :
    start_spec start -∗ probe_spec entry -∗ unfolds_loop (probe_loop entry) body -∗
    known_spec (known_binding start body).
  Proof.
    iIntros "#Hstart #Hentry #Hloop !>" (x key h w Hvalid) "Hx Hkey Hw".
    iPoseProof (implement_probe_loop entry with "Hentry") as "#Hstep".
    iPoseProof (implement_loop _ _ _ _ with "Hloop Hstep") as "#Hbody".
    iPoseProof ("Hstart" $! x key h w with "[//] Hx Hkey Hw") as "H".
    iApply (run_wand start with "H"). iIntros (pos) "(-> & Hx & Hkey & Hw)".
    iPoseProof ("Hbody" $! (x,key,h,first m kind x h w) w with "[Hx Hkey Hw]") as "H".
    { rewrite /probe_input /=. iFrame. iPureIntro. by apply InitialProbe. }
    iApply (run_wand body with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hprobe) "(Hx & Hkey & Hw)". iExists after. by iFrame.
  Qed.

  Definition hash_safe :=
    forall w x key h mid, valid w x -> compute_hash m key w (Returned h) mid -> valid mid x.

  Definition lookup_binding (hash_key : binding Σ O (api_result hash E))
      (find : binding Σ input result) : binding Σ (O * O) result.
  Proof.
    refine {| run := λ a Φ, run hash_key a.2 (λ out, match out with
    | Returned h => run find (a,h) Φ
    | Raised e => Φ (Raised e)
    end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros ([h|e]) "H".
    - by iApply (run_wand with "H Hk").
    - by iApply "Hk".
  Defined.

  Definition lookup_spec (entry : binding Σ (O * O) result) : iProp Σ :=
    (□ ∀ x key w, ⌜valid w x⌝ -∗ hold x -∗ hold key -∗ runtime w None -∗
      run_effect runtime entry (x,key) (table_lookup m kind x key) w
        (λ _ _, hold x ∗ hold key))%I.

  (* Hash once, including when a callback makes the subsequent probe
     restart. A hash error bypasses all reads of the backing table. *)
  Lemma implement_lookup hash_key find :
    hash_safe -> unary_spec runtime root (compute_hash m) hash_key -∗
    known_spec find -∗ lookup_spec (lookup_binding hash_key find).
  Proof.
    intros Hsafe. iIntros "#Hhash #Hfind !>" (x key w Hvalid) "Hx Hkey Hw".
    iApply (run_unary _ _ _ hash_key key key w with "Hhash [Hkey] Hw"); first by iFrame.
    iIntros (raw mid Hhash) "[_ Hkey] Hw". destruct raw as [h|e].
    - have Htable := Hsafe _ _ _ _ _ Hvalid Hhash.
      iPoseProof ("Hfind" $! x key h mid with "[//] Hx Hkey Hw") as "H".
      iApply (run_wand find with "H"). iIntros (out) "H".
      iDestruct "H" as (after Hprobe) "[Hrefs Hw]".
      iExists after. iFrame. iPureIntro. by exists (Returned h), mid.
    - iExists mid. iFrame. iPureIntro. by exists (Raised e), mid.
  Qed.
End Probe.
