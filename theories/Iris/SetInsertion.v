From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectLoop Number Calls Mutation HashProbe
  SetInsertion.
From SnakeEyes.Iris Require Import Contract Effects Publication LengthConversion Comparison
  Loop EffectLoop.

Section Search.
  Context {Σ : gFunctors} {W O P E : Type} {maximum : Z} `{EqDecision O}.
  Variable m : probe_protocol W O P E maximum.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable valid : W -> O -> Prop.
  Local Notation hash := (hash_value maximum).
  Local Notation args := (O * O * hash)%type.
  Local Notation state := (args * set_cursor P)%type.
  Local Notation ticket := (state * nat * nat * O)%type.
  Local Notation root := (logical_handle hold).
  Local Notation choice := (insertion_plan O P).
  Local Notation step := (api_result (decision P) E).
  Local Notation result := (api_result (option set_slot) E).

  Definition inputs (a : args) := (hold a.1.1 ∗ hold a.1.2)%I.
  Definition valid_receiver (a : args) w := valid w a.1.1.
  Definition initial (a : args) := start m a.1.1 a.2.
  Definition action (a : args) := insertion_step m a.1.1 a.1.2 a.2.

  Definition candidate (plan : choice) : iProp Σ :=
    match plan with Compare _ _ resident => hold resident | Direct _ => emp%I end.

  Definition read_spec (read : binding Σ state choice) : iProp Σ :=
    (□ ∀ x key h c w, ⌜active m x key h valid c w⌝ -∗ hold x -∗ hold key -∗ runtime w None -∗
      run read (x,key,h,c) (λ plan, ⌜plan = inspect_slot m x key h c w⌝ ∗
        hold x ∗ hold key ∗ candidate plan ∗ runtime w None))%I.

  Definition check_spec (check : binding Σ ticket (decision P)) : iProp Σ :=
    (□ ∀ x key h c stamp i resident w, ⌜inspected m x key h valid c stamp i resident false w⌝ -∗
      hold x -∗ hold key -∗ runtime w None -∗
      run check ((x,key,h,c),stamp,i,resident) (λ d,
        ⌜d = review m x h c stamp i resident false w⌝ ∗ hold x ∗ hold key ∗ runtime w None))%I.

  (* The resident is pinned across rich comparison. Only a negative
     answer needs a subsequent read of the table and saved identity. *)
  Definition step_binding (read : binding Σ state choice)
      (compare : binding Σ (O * O * Calls.comparison) (api_result bool E))
      (drop : binding Σ O unit) (check : binding Σ ticket (decision P)) : binding Σ state step.
  Proof.
    refine {| run := λ a Φ, run read a (λ plan, match plan with
    | Direct next => Φ (Returned next)
    | Compare stamp i resident => run compare (resident,a.1.1.2,Equal) (λ out,
        run drop resident (λ _, match out with
        | Raised e => Φ (Raised e)
        | Returned true => Φ (Returned (inr None))
        | Returned false => run check (a,stamp,i,resident) (λ d, Φ (Returned d))
        end))
    end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand read with "H").
    iIntros ([d|stamp i resident]) "H"; first by iApply "Hk".
    iApply (run_wand compare with "H"). iIntros (out) "H".
    iApply (run_wand drop with "H"). iIntros (_) "H".
    destruct out as [[]|e]; [by iApply "Hk"| |by iApply "Hk"].
    iApply (run_wand check with "H"). iIntros (d) "H". by iApply "Hk".
  Defined.

  Local Notation one := (step_spec runtime inputs valid_receiver initial action).

  Lemma implement_step read compare drop check :
    read_spec read -∗ generic_rich_bool_spec (comparison m) runtime root eq compare -∗
    drop_value_spec runtime hold (release_key m) drop -∗ check_spec check -∗
    one (step_binding read compare drop check).
  Proof.
    iIntros "#Hread #Hcmp #Hdrop #Hcheck !>" ([[x key] h] c w Hactive) "[Hx Hkey] Hw".
    iPoseProof ("Hread" $! x key h c w with "[//] Hx Hkey Hw") as "H".
    iApply (run_wand read with "H"). iIntros (p) "(-> & Hx & Hkey & Hr & Hw)".
    rewrite /action /insertion_step /=.
    destruct (inspect_slot m x key h c w) as [d|stamp i resident] eqn:Hplan.
    - iExists w. by iFrame.
    - iPoseProof ("Hcmp" $! resident key Equal resident key Equal w
        with "[//] [Hr] [Hkey] Hw") as "H"; [by iFrame|by iFrame|].
      iApply (run_wand compare with "H"). iIntros (answer) "H".
      iDestruct "H" as (mid Hcmp) "([[_ Hr] [_ Hkey]] & Hw)".
      iApply (run_wand drop with "(Hdrop Hr Hw)"). iIntros (_) "H".
      iDestruct "H" as (after Hdrop) "Hw".
      have Htest : collision m key resident w answer after by exists mid.
      destruct answer as [[]|e].
      + iExists after. iFrame. iPureIntro. by exists (Returned true),after.
      + iPoseProof ("Hcheck" $! x key h c stamp i resident after
          with "[] Hx Hkey Hw") as "H"; first by iPureIntro; exists w.
        iApply (run_wand check with "H"). iIntros (d) "(-> & Hx & Hkey & Hw)".
        iExists after. iFrame. iPureIntro. by exists (Returned false),after.
      + iExists after. iFrame. iPureIntro. by exists (Raised e),after.
  Qed.

  Definition search_spec := iteration_spec runtime inputs valid_receiver initial action.

  Lemma implement_search begin read compare drop check body :
    start_spec runtime inputs valid_receiver initial begin -∗
    read_spec read -∗ generic_rich_bool_spec (comparison m) runtime root eq compare -∗
    drop_value_spec runtime hold (release_key m) drop -∗ check_spec check -∗
    unfolds_loop (iteration (step_binding read compare drop check)) body -∗
    search_spec (initialized begin body).
  Proof.
    iIntros "#Hbegin #Hread #Hcmp #Hdrop #Hcheck #Hbody".
    iPoseProof (implement_step _ _ _ _ with "Hread Hcmp Hdrop Hcheck") as "#Hstep".
    iApply (implement_iteration with "Hbegin Hstep Hbody").
  Qed.
End Search.
