From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text ParseArgs ParseKeywords ParseUnits
  ParseSchedule ParseSparse.
From SnakeEyes.Iris Require Import Contract ParseUnits ParseSchedule.

Definition arguments (H F N C D : Type) := (H * H * F * N * C * list D)%type.
Definition ordering (H : Type) := (list bool * list H * api_result unit problem)%type.

Section Parser.
  Context {Σ : gFunctors} {W O A Y E H F N C D : Type}.
  Variable kw : keyword_model W O E.
  Variable m : unit_model W O A Y E.
  Variable permit : A -> O -> W -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable reference : H -> option O -> iProp Σ.
  Variable slot : A -> D -> cell_state Y -> iProp Σ.
  Variable name : F -> text -> iProp Σ.
  Variable table : N -> list text -> iProp Σ.
  Variable cursor : C -> list D -> iProp Σ.

  Local Notation loan := (λ h x, reference h (Some x)).
  Local Notation call := (arguments H F N C D).
  Local Notation diagnose := (raise (parser_ops kw)).

  Definition profile count p us (ds : list D) bytes names arg dict w :=
    valid kw m permit p us bytes names arg dict w /\
    length us = count /\ length ds = count.

  Definition keyword_spec count (entry : binding Σ call (answer Y E)) :=
    (□ ∀ h k f ns c ds p us bytes names arg dict w,
      ⌜profile count p us ds bytes names arg dict w⌝ -∗
      reference h arg -∗ reference k dict -∗ name f bytes -∗ table ns names -∗ cursor c ds -∗
      fresh slot us ds -∗ runtime w None -∗ run entry (h,k,f,ns,c,ds) (λ r,
        reference h arg ∗ reference k dict ∗ name f bytes ∗ table ns names ∗ cursor c ds ∗
        result_post runtime slot (parse kw m p us names arg dict) us ds w r))%I.

  Variable prepare : binding Σ call (ordering H).
  Variable visit : binding Σ (D * H) (unit_result Y E).
  Variable undo : binding Σ D unit.
  Variable report_error : binding Σ problem E.

  (* This rule describes stable input loans. The order is a logical
     plan of reachable conversions and possible final errors. No later
     error is installed until all scheduled conversions have succeeded. *)
  Definition prepare_spec count :=
    (□ ∀ h k f ns c ds p us bytes names arg dict w,
      ⌜profile count p us ds bytes names arg dict w⌝ -∗
      reference h arg -∗ reference k dict -∗ name f bytes -∗ table ns names -∗ cursor c ds -∗
      runtime w None -∗ run prepare (h,k,f,ns,c,ds) (λ order,
        name f bytes ∗ table ns names ∗ cursor c ds ∗ runtime w None ∗
        ∃ plan hs, ⌜feasible kw p names arg dict w plan ∧
          order = (mask (writes plan),hs,status plan)⌝ ∗
        loans loan hs (inputs (writes plan)) ∗
        (loans loan hs (inputs (writes plan)) -∗ reference h arg ∗ reference k dict)))%I.

  Definition keyword_entry : binding Σ call (answer Y E).
  Proof.
    refine {| run := λ a Φ, run prepare a (λ order,
      run (schedule_entry visit undo report_error) (a.2,order.1.1,order.1.2,order.2) Φ) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros (order) "H". by iApply (run_wand with "H Hk").
  Defined.

  Theorem implement_keywords count :
    prepare_spec count -∗ visit_spec_for m runtime loan slot visit undo permit -∗
    report_spec report_error runtime diagnose -∗ keyword_spec count keyword_entry.
  Proof.
    iIntros "#Hprepare #Hvisit #Hreport !>" (h k f ns c ds p us bytes names arg dict w Hok)
      "Hh Hk Hf Hns Hc Hd Hw".
    iPoseProof ("Hprepare" $! h k f ns c ds p us bytes names arg dict w
      with "[//] Hh Hk Hf Hns Hc Hw") as "H".
    destruct Hok as [(Hfmt & _ & Hsafe) [<- Hlen]].
    iApply (run_wand with "H"). iIntros (order) "(Hf & Hns & Hc & Hw & H)".
    iDestruct "H" as (plan hs [Hplan ->]) "[Hloans Hclose]".
    have Hbound := ready_length kw m _ _ _ _ _ _ _ _ Hfmt Hplan.
    iPoseProof (run_schedule visit undo report_error m runtime loan slot diagnose
      permit us ds hs plan w Hlen Hbound (Hsafe _ Hplan)
      with "Hvisit Hreport Hloans Hd Hw") as "H".
    iApply (run_wand with "H"). iIntros (r) "[Hloans H]".
    iDestruct ("Hclose" with "Hloans") as "[Hh Hk]". iFrame "Hh Hk Hf Hns Hc".
    iDestruct "H" as (after Hrun) "[Hd Hw]".
    iExists after. iFrame. iPureIntro. by exists plan.
  Qed.
End Parser.
