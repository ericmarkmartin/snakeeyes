From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Lookup OptionalStatus OptionalCheck.
From SnakeEyes.Iris Require Import Contract Reference OptionalObject OptionalStatus Loan Realization.

Section Check.
  Context {Σ : gFunctors} {W O E A X H V P : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable input : A -> X -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable owns : H -> O -> iProp Σ.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable action : X -> effect W (option O) E.
  Variable test : V -> bool -> iProp Σ.
  Variable inspect : P -> bool -> iProp Σ.
  Variable drop : binding Σ V unit.
  Variable probe : binding Σ unit P.
  Local Notation dispose := (λ x, release x None).

  (* The ordinary release contract returns an existential world.
     Control flow never inspects that world to choose its status. *)
  Lemma supplied_services out :
    release_spec runtime denotes owns release drop -∗ indicator_spec runtime inspect probe -∗
    service inspect drop probe (λ w _, runtime w) denotes owns dispose out.
  Proof.
    iIntros "#Hdrop #Hprobe". destruct out as [[x|]|e]; try done.
    iIntros (v w) "Hv Hw". by iApply ("Hdrop" $! v (Some x) w None with "Hv Hw").
  Qed.

  Definition checked_optional (get : binding Σ A V) :=
    loan_binding get (classifier test inspect drop probe).

  Lemma realize_checked get :
    realizable get -> realizable drop -> realizable probe -> realizable (checked_optional get).
  Proof. intros Hget Hd Hp. apply realize_loan; first done. by apply realize_classifier. Qed.

  Definition status_post p x w z :=
    (input p x ∗ ∃ out after,
      ⌜check_action release (action x) w out after⌝ ∗
      ⌜z = (encode_result (λ b : bool, if b then 1%Z else 0%Z) (-1)%Z out).1⌝ ∗
      runtime after (pending out))%I.

  Theorem run_checked get p x w :
    optional_spec runtime input denotes owns action get -∗
    release_spec runtime denotes owns release drop -∗
    indicator_spec runtime inspect probe -∗ test_spec denotes owns test -∗
    input p x -∗ runtime w None -∗
    run (checked_optional get) p (status_post p x w).
  Proof.
    iIntros "#Hget #Hdrop #Hprobe #Htest Hp Hw".
    iApply (run_wand with "(Hget Hp Hw)"). iIntros (v) "[Hp H]".
    iDestruct "H" as (r mid Hrun) "[Hv Hw]".
    iPoseProof (run_classifier test inspect drop probe (λ u _, runtime u) denotes owns
      dispose mid r v with "Htest [] Hv Hw") as "H".
    { by iApply (supplied_services with "Hdrop Hprobe"). }
    iApply (run_wand with "H"). iIntros (z) "[-> H]".
    iDestruct "H" as (after Hafter) "Hw". iFrame "Hp".
    iExists (presence_result r),after. rewrite presence_code presence_pending.
    iFrame "Hw". iSplit; last done. iPureIntro. by exists r,mid.
  Qed.
End Check.
