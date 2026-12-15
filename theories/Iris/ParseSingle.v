From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text ParseArgs ParseUnits ParseSchedule ParseSingle.
From SnakeEyes.Iris Require Import Contract ParseUnits ParseSchedule.

Definition provided {O} (arg : option O) :=
  match arg with Some _ => true | None => false end.
Definition handles {H} (h : H) (flag : bool) := if flag then Some h else None.

Section Single.
  Context {Σ : gFunctors} {W O A Y E H F D : Type}.
  Variable m : unit_model W O A Y E.
  Variable permit : A -> O -> W -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable reference : H -> option O -> iProp Σ.
  Variable slot : A -> D -> cell_state Y -> iProp Σ.
  Variable name : F -> text -> iProp Σ.
  Local Notation args := (H * F * list D)%type.
  Local Notation receiver := (λ h x, reference h (Some x)).
  Local Notation diagnose := (raise (ParseUnits.arguments m)).

  Definition admitted count w arg n us (ds : list D) bytes :=
    profile m count n us ds bytes ∧ safe m permit n us arg w.
  Definition single_spec count :=
    positional_spec_for runtime slot name reference (parse m) (admitted count).

  Lemma run_one entry h f d a x bytes w :
    matches_body (spelling m a) bytes -> permit a x w ->
    single_spec 1 entry -∗ receiver h x -∗ name f bytes -∗
    slot a d Unchanged -∗ runtime w None -∗
    run entry (h,f,[d]) (λ r, receiver h x ∗ name f bytes ∗ ∃ out after,
      ⌜r = single out ∧ advance m a x w out after⌝ ∗
      slot a d (initial (step_of out)) ∗ runtime after (unit_error out)).
  Proof.
    intros Hfmt Hpermit.
    apply (run_one_for m runtime slot name reference (parse m) (admitted 1)
      entry h f d (Some x) a x bytes w).
    - intros r after. apply convert.
    - split; last by apply safe_one. rewrite /profile /valid /body /= !app_nil_r.
      repeat split; try done. change (1 <= 8)%nat. lia.
  Qed.

  (* Only the single required argument path lends a handle to the
     conversion engine. Reading the header and testing for null do
     not acquire a new root, even when the object is itself a tuple. *)
  Lemma lend n count h arg :
    n <= count ->
    let physical := plan n count (handles h (provided arg)) in
    let logical := plan n count arg in
    reference h arg -∗
      ⌜mask (writes physical) = mask (writes logical) ∧ status physical = status logical⌝ ∗
      loans receiver (inputs (writes physical)) (inputs (writes logical)) ∗
      (loans receiver (inputs (writes physical)) (inputs (writes logical)) -∗ reference h arg).
  Proof.
    intros Hle physical logical. unfold physical, logical. rewrite !plan_cases //. iIntros "H".
    destruct count as [|[|k]], n as [|[|n]],arg; simpl;
      (iSplit; first done).
    all: rewrite /loans /=.
    all: try (iSplitR "H"; [done|iIntros "_"; iExact "H"]).
    iSplitL "H"; [by iFrame|iIntros "[H _]"; iExact "H"].
  Qed.

  Variable header : binding Σ args (nat * bool).
  Variable visit : binding Σ (D * H) (unit_result Y E).
  Variable undo : binding Σ D unit.
  Variable report_error : binding Σ problem E.

  Definition header_spec count :=
    (□ ∀ h f ds arg n us bytes, ⌜profile m count n us ds bytes⌝ -∗
      reference h arg -∗ name f bytes -∗ run header (h,f,ds) (λ r,
        ⌜r = (n,provided arg)⌝ ∗ reference h arg ∗ name f bytes))%I.

  Definition entry : binding Σ args (answer Y E).
  Proof.
    refine {| run := λ a Φ, run header a (λ r,
      let s := plan r.1 (length a.2) (handles a.1.1 r.2) in
      run (schedule_entry visit undo report_error)
        (a.2,mask (writes s),inputs (writes s),status s) Φ) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros (r) "H". by iApply (run_wand with "H Hk").
  Defined.

  Theorem implement_single count :
    header_spec count -∗ visit_spec_for m runtime receiver slot visit undo permit -∗
    report_spec report_error runtime diagnose -∗ single_spec count entry.
  Proof.
    iIntros "#Hheader #Hvisit #Hreport !>". iIntros (h f ds arg us n bytes w [Hok Hsafe]) "Hh Hf Hd Hw".
    iPoseProof ("Hheader" $! h f ds arg n us bytes with "[//] Hh Hf") as "H".
    destruct Hok as [[[Hle _] _] [<- Hlen]].
    iApply (run_wand with "H"). iIntros (r) "(%He & Hh & Hf)". subst r. cbn [fst snd].
    iDestruct (lend n (length us) h arg Hle with "Hh") as "(%Hplan & Hloan & Hclose)".
    destruct Hplan as [Hmask Hlast].
    rewrite Hlen Hmask Hlast.
    iPoseProof (run_schedule visit undo report_error m runtime receiver slot diagnose permit us ds
      _ (plan n (length us) arg) w Hlen (plan_bound _ _ _ Hle) Hsafe
      with "Hvisit Hreport Hloan Hd Hw") as "H".
    iApply (run_wand with "H"). iIntros (out) "[Hloan H]".
    iFrame "Hf H". by iApply "Hclose".
  Qed.
End Single.
